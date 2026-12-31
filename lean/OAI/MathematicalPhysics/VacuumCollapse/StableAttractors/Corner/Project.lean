module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Stage

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Polishing a stage (real projection)

At a positive-order tick we project on real fields by averaging with
the conjugate mirror, i.e. interchanging harmonics k and -k and taking
complex conjugates.

Our stage invariant already ensures reality below this tick; besides
restricting the change to this tick, this makes the projection compatible
with products (thus with all reads, including residuals). Matching is
preserved too. On an inner step we must also take care
of the radiation data, so we give the results abstractly for coils
related by polishing. Main lemma: `Polish.close`, on projecting away complex parts
as the final step of solving for a row or column.
-/

open ER Veil Focus Focus.Rows Filter Topology
open scoped Accelerate
attribute [local instance] branchFinite

variable {h : Hub} {K : Scale} {f g : Face} {n m : ℕ} {z y : Tick} {i : Tone}
  {c d : ℋ Coil} {u v : ℋ W} {l : Front}

/-! ### Projection identity -/

section
open Finset
variable {u v u' v' : Sheet} {x : Pt} {S : Set Pt}
variable {w w' : W}

/-- Average with the mirror. -/
def shade {α : Type*} [Star α] [Add α] [SMul ℝ α] (u v : α) : α :=
  (1/2 : ℝ) • (u + star v)

theorem shade_star (a b : ℂ) : star (shade a b) = shade b a := by
  rw [shade, shade, star_smul, star_trivial, star_add, star_star, add_comm]

theorem shade_zero {α : Type*} [AddCommMonoid α] [DistribSMul ℝ α]
    [StarAddMonoid α] : shade (0 : α) 0 = 0 := by rw [shade, star_zero, add_zero, smul_zero]

theorem shade_add {α : Type*} [AddCommMonoid α] [DistribSMul ℝ α] [StarAddMonoid α]
    (a b c d : α) : shade (a+c) (b+d) = shade a b + shade c d := by
  rw [shade, shade, shade, ← smul_add, star_add, add_add_add_comm]

theorem shade_self {a b : ℂ} (e : b = star a) : shade a b = a := by
  rw [e, shade, star_star, ← two_smul ℝ a, one_div, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem shade_smul (a b c d : ℂ) (e : star d = c) :
    shade (c * a) (d * b) = c * shade a b := by
  rw [shade, shade, star_mul', e, ← mul_add, mul_smul_comm]

/-- Projection through this tick, with fixed points at lower ticks and zero tick. -/
structure Mirror (S : Set Pt) (z : Tick) (u v : Sheet) : Prop where
  soft : Soft S z u
  lower (y : Tick) : y = 0 ∨ y < z → Same S y u v
  top (i : Tone) (_ : i.tick ≤ z) (x : Pt) (_ : x ∈ S) :
    coef i v x = shade (coef i u x) (coef i.opp u x)

namespace Mirror

theorem truth (p : Mirror S z u v) : TrueTo S z v := by
  intro i t x hx
  rw [p.top i t x hx, p.top i.opp (by simpa) x hx, Tone.opp_opp, shade_star]

theorem low_le (t : y = 0 ∨ y < z) : y ≤ z := t.elim (fun e => e.le.trans (Tick.zero_le z)) le_of_lt

theorem unchanged (s : Soft S z u) (t : TrueTo S z u) (e : Same S z u v) : Mirror S z u v where
  soft := s
  lower _ a _ l := e _ (l.trans (low_le a))
  top i l x hx := ((shade_self (t i l x hx)).trans (e _ l hx)).symm

theorem add (p : Mirror S z u v) (q : Mirror S z u' v') :
    Mirror S z (u+u') (v+v') where
  soft := p.soft.add q.soft
  lower _ a := (p.lower _ a).add (q.lower _ a)
  top i t x hx := by simp [p.top i t x hx, q.top i t x hx, shade_add]

theorem ang (p : Mirror S z u v) : Mirror S z (angDer u) (angDer v) where
  soft := p.soft.ang
  lower _ a := (p.lower _ a).ang
  top i t x hx := by
    simp only [coef_angDer, Pi.smul_apply, smul_eq_mul, p.top i t x hx]
    exact (shade_smul _ _ _ _ (by simp)).symm

theorem dagger_low (p : Mirror S z u v) (l : i.tick = 0 ∨ i.tick < z) (hx : x ∈ S) :
    coef i (dagger u) x = coef i u x := by
  change star (coef i.opp u x) = _
  rw [p.lower _ l _ le_rfl hx, p.lower _ l _ (by simp) hx, p.truth i (low_le l) x hx, star_star]

theorem mid (p : Mirror S z u v) (l : i.tick ≤ z) (hx : x ∈ S) :
    coef i v x = (1/2 : ℂ) * (coef i u x + coef i (dagger u) x) := by
  rw [p.top i l x hx, shade, Complex.real_smul]
  push_cast; rfl

theorem mul (p : Mirror S z u v) (q : Mirror S z u' v') :
    Mirror S z (u*u') (v*v') where
  soft := p.soft.mul q.soft
  lower _ a := (p.lower _ a).mul (q.lower _ a)
  top i t x hx := by
    -- In every split at least one factor is in the fixed range
    -- (so real there by the mirror formula).
    change _ = _ • (coef i (u*u') x + coef i (dagger (u*u')) x)
    simp only [map_mul, coef_mul, Finset.sum_apply, Pi.mul_apply,
      ← sum_add_distrib, Complex.real_smul, mul_sum]
    refine sum_congr rfl ?_
    rintro ⟨a, b⟩ h
    have m : Tone.Mix a b i := Tone.mem_splits.mp h
    dsimp only
    rw [p.mid (m.le_left.trans t) hx, q.mid (m.le_right.trans t) hx]
    push_cast
    by_cases eb : b = 0
    · rw [q.dagger_low (.inl (by simp [eb])) hx]; ring
    · rw [p.dagger_low (.inr ((m.lt_left eb).trans_le t)) hx]; ring

end Mirror

theorem Z_add (pw : DifferentiableAt ℝ w x) (pw' : DifferentiableAt ℝ w' x)
    (r : Pt → ℝ) (s : Fin 4) :
    Z r s (w + w') x = Z r s w x + Z r s w' x := by
  rw [Z_eval, Z_eval, Z_eval, fderiv_add pw pw']; rfl

theorem Z_star (r : Pt → ℝ) (s : Fin 4) :
    Z r s (star w) x = star (Z r s w x) := by simp [Z, pd_star]

theorem Mirror.vec (p : Mirror (f.zone h) z u v) (s : Fin 4) :
    Mirror (f.zone h) z (f.vec s u) (f.vec s v) where
  soft := p.soft.vec s
  lower _ a := (p.lower _ a).vec Face.open_zone _
  top i t x hx := by
    have germ : coef i v =ᶠ[𝓝 x] shade (coef i u) (coef i.opp u) :=
      eq_germ (fun y => p.top i t y) Face.open_zone hx
    rw [coef_vec, Z_germ germ]
    have d := (p.soft i t x hx).diff le_top
    have e : DifferentiableAt ℝ (star (coef i.opp u)) x :=
      Complex.conjCLE.differentiableAt.comp x
        ((p.soft i.opp (by simpa) x hx).diff le_top)
    rw [shade, Z_const_smul, Z_add d e, Z_star]
    rfl

theorem mirror_pass (hh : h.Good) :
    Pass h (fun _ : Bool => f) (fun u => Mirror (f.zone h) z (u false) (u true)) where
  atom r := .unchanged (.atom hh r) ((atom_twin hh r).calm f z).truth .refl
  add := Mirror.add
  mul := Mirror.mul
  ang := Mirror.ang
  vec _ _ p := Mirror.vec p _

end

/-! ### The stage invariant -/

def halfL : ℂ →L[ℝ] ℂ := (1/2 : ℝ) • ContinuousLinearMap.id ℝ ℂ

theorem Joint.shade {a : ℝ} {r s r' s' : W}
    (p : Joint h a n m r s) (q : Joint h a n m r' s') :
    Joint h a n m (shade r r') (shade s s') :=
  (p.add (q.clm Complex.conjCLE)).rsmul _

theorem Imprint.shade (p : Imprint h K f l n u) (q : Imprint h K f l n v) :
    Imprint h K f l n (shade u v) :=
  (p.add (q.clm Complex.conjCLE)).clm halfL

theorem Regular.shade {G : Gauge} {S : Set Pt} (p : Regular G S u) (q : Regular G S v) :
    Regular G S (shade u v) :=
  (p.add (q.clm Complex.conjCLE.toContinuousLinearMap)).clm halfL

theorem Stamp.shade (p : Stamp h K f l i u) (q : Stamp h K f l i.opp v)
    (pos : 0 < i.n) : Stamp h K f l i (shade u v) := by
  refine high pos (p.toImprint.shade ?_) fun s => ?_
  · simpa using q.toImprint
  have t : ¬(Strand.front f l).used i.opp.k := by
    cases l <;> simpa [Strand.used] using s
  evt [p.pin (.mute s), q.pin (.mute t)] with a b
  intro x hx
  change Corner.shade (u x) (v x) = 0
  rw [a hx, b hx]
  exact shade_zero

def Mid (S : Set Pt) (i : Tone) (u v : ℋ Sheet) :=
  Ev (Set.EqOn (shade (coef i u) (coef i.opp u)) (coef i v) S)

theorem Mid.same {S : Set Pt} {u v : ℋ Sheet} (t : Ev (RealTone S u i))
    (e : Ev (Set.EqOn (coef i u) (coef i v) S)) : Mid S i u v := by
  evt [t, e] with t e
  exact fun _ hx => (shade_self (t _ hx)).trans (e hx)

/-- At a stage on `f`, polish the fronts on that face (also outer fronts
when doing an inner step). -/
structure Polish (h : Hub) (f : Face) (z : Tick) (c d : ℋ Coil) : Prop where
  lower : Coincide h (prior z) c d
  keep : Ev (Keep h z c d)
  mid (g : Face) (_ : (post f z).has g z) (i : Tone) (_ : i.tick = z) (l : Front) :
    Mid (g.zone h) i (c (.front g l)) (d (.front g l))

theorem Win.shade {w v a : W} (s : Win h f n w) (t : Win h f n v)
    (p : Plain h f n w) (q : Plain h f n v) (e : Set.EqOn (shade w v) a (f.zone h)) :
    Win h f n a := by
  have r := q.clm Complex.conjCLE
  have b := s.add (t.clm q Complex.conjCLE) p r
  exact (b.clm (p.add r) halfL).congr ((p.add r).clm halfL) e

namespace Polish
variable (p : Polish h f z c d) (p₀ : Stage h K f z c)
include p p₀

theorem front (s : (post f z).has g i.tick) (l : Front) :
    Mid (g.zone h) i (c (.front g l)) (d (.front g l)) := by
  rcases (post_le s).lt_or_eq with t|e
  · exact .same (p₀.honest g i t l) (p.lower.fr g i t l)
  · exact p.mid g (e ▸ s) i e l

theorem frCell {δ : Bool} (s : (post f z).has g ⟨n, δ⟩) (k : ℤ) (l : Front) :
    Ev (Set.EqOn
      (shade (cell n k δ (c (.front g l))) (cell n (-k) δ (c (.front g l))))
      (cell n k δ (d (.front g l))) (g.zone h)) := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|bad
  · simp only [cell_self, cell_opp_self]
    exact p.front p₀ s l
  have b : ¬Tone.Admits n (-k) := forbidden_opp bad
  simp only [cell_nil bad, cell_nil b, shade_zero]
  exact Ev.all fun _ => rfl

theorem layout : Layout h K (post f z) d where
  bg i s := (p₀.bg i s).congr
    (fun l => p.keep.mono fun q => q l _ (post_le s))
    (fun l => p.keep.mono fun q => q l _ (by simpa using post_le s))
  stamps g i s := by
    rcases (post_le s).lt_or_eq with t|e
    · exact (p₀.stamps g i s).congr (p.lower.fr g i t)
    · intro l
      exact ((p₀.stamps g i s l).shade (p₀.stamps g i.opp (by simpa) l)
        (tone_high p₀.pos e)).congr (p.front p₀ s l)
  seam n m δ s t k l := by
    evt [p₀.seam n m δ s t k l, p₀.seam n m δ s t (-k) l,
      p.frCell p₀ s k l, p.frCell p₀ t k l] with a b u v
    exact (a.shade b).congr u v

/-- All reads satisfy the projection identity. -/
theorem mirror (s : (post f z).has g y) (r : Read) :
    Ev (Mirror (g.zone h) y (c.read h g r) (d.read h g r)) := by
  have a : Ev (∀ l, Mirror (g.zone h) y (c (.front g l)) (d (.front g l))) := by
    refine Ev.forall_finite.mpr fun l => ?_
    have low : Ev (∀ i : Tone, i.tick < z →
        Set.EqOn (coef i (c (.front g l))) (coef i (d (.front g l))) (g.zone h)) :=
      gather_lt fun i t => p.lower.fr g i t l
    have top : Ev (∀ i : Tone, i.tick ≤ y →
        Set.EqOn (shade (coef i (c (.front g l))) (coef i.opp (c (.front g l))))
          (coef i (d (.front g l))) (g.zone h)) :=
      gather fun _ e => p.front p₀ ((post f z).down s e) l
    evt [low, top, (p₀.cast s).fabric.bare] with u v b
    refine ⟨(b.front l).soft, fun j t i e => u i (e.trans_lt ?_),
      fun i e _ hx => (v i e hx).symm⟩
    rcases t with rfl|t
    · exact lt_of_le_of_ne (Tick.zero_le z) p₀.ne.symm
    · exact t.trans_le (post_le s)
  evt [a, p.keep, Ev.forall_finite.mpr (p₀.cast s).truth, (p₀.cast s).fabric.bare] with a b t u
  exact (mirror_pass (f := g) p₀.good).read (pair c d)
    (fun l => .unchanged ((u.bg l).lift p₀.good g).soft ((t l).lift g)
      fun i e => (b l).lift g i (e.trans (post_le s))) a r

/-- Close a stage that has reached the target equations, by real projection. -/
theorem close (e : Eiks h f z c) (w : Waves h f z c) :
    Scene h K (post f z) d where
  toLayout := p.layout p₀
  honest g i s l := (p.mirror p₀ s (.front l)).mono fun q => q.truth _ le_rfl
  eik g i s B := by
    have o : (post f z).has g i.opp.tick := by simpa
    evt [p.mirror p₀ s (.eik B), p₀.endEik e s B, p₀.endEik e o B,
      (p₀.toLayout.read p₀.good s (.eik B)).plain, (p₀.toLayout.read p₀.good o (.eik B)).plain]
      with q a b u v
    rw [Tone.n_opp] at b v
    exact a.shade b u v fun x hx => (q.top i le_rfl x hx).symm
  wave g i s a l := by
    have o : (post f z).has g i.opp.tick := by simpa
    evt [p.mirror p₀ s (g.live l), p₀.endWave w s a l, p₀.endWave w o (by simpa) l]
      with q a b
    intro x hx
    rw [q.top i le_rfl x hx, a x hx, b x hx, shade_zero]

theorem regularMean (reg : Coil.RegularMean h K c z) : Coil.RegularMean h K d z := by
  intro i hi k l
  obtain ⟨u, ru, eu⟩ := reg i hi k l
  obtain ⟨v, rv, ev⟩ := reg i.opp (by simpa) (by simpa) l
  refine ⟨shade u v, ru.shade rv, ?_⟩
  evt [p.mirror p₀ (post_outer.mpr le_rfl) (.wave l), eu, ev] with q a b
  intro x hx
  have t : coef i (d.outerWave h l) x =
      shade (coef i (c.outerWave h l) x) (coef i.opp (c.outerWave h l) x) := q.top i hi.le x hx
  rw [t, a x hx, b x hx]
  change _ = _ • shade (u x) (v x)
  simp only [Complex.real_smul]
  exact shade_smul _ _ _ _ (by simp)

end Polish

/-! ### Polishing edits -/

/-- Polish an edit: project the **result**, return the corresponding edit. -/
def glaze (c : Coil) (f : Face) (F : Edit) : Edit :=
  fun l i =>
    shade (coef i (c (.front f l)) + F l i) (coef i.opp (c (.front f l)) + F l i.opp) -
      coef i (c (.front f l))

def Glazed (h : Hub) (f : Face) (z : Tick) (c : ℋ Coil) (F G : ℋ Edit) :=
  ∀ i : Tone, i.tick = z → ∀ l, Ev (Set.EqOn (glaze c f F l i) (G l i) (f.zone h))

variable {F G : ℋ Edit}

theorem glazed : Glazed h f z c F (glaze c f F) :=
  fun _ _ _ => Ev.all fun _ => rfl

/-- Starting from real fields, just project the **increment** instead. -/
theorem Glazed.honest (p : ∀ i : Tone, i.tick = z → Honest h f i c)
    (q : ∀ i : Tone, i.tick = z → ∀ l,
      Ev (Set.EqOn (G l i) (shade (F l i) (F l i.opp)) (f.zone h))) :
    Glazed h f z c F G := by
  intro i t l
  evt [p i t l, q i t l] with a b
  rw [glaze, shade_add]
  intro x hx
  rw [b hx]
  change shade (coef i (c (.front f l)) x) _ + _ - _ = _
  rw [shade_self (a x hx), add_sub_cancel_left]

theorem polish_twist {F G : ℋ (Face → Edit)}
    (p : ∀ g, (post f z).has g z → Glazed h g z c (F g) (G g)) :
    Polish h f z (twist c z F) (twist c z G) where
  lower := twist_lower.symm.trans twist_lower
  keep := Ev.all (by intro _ l i _ x _; simp [twist, editFace_bg])
  mid g s i hi l := by
    evt [p g s i hi l] with a
    simp only [twist_fr, Tone.tick_opp, hi, ite_true]
    intro x hx
    rw [Pi.add_apply, ← a hx, glaze, Pi.sub_apply, add_sub_cancel]

theorem Glazed.polish (p : Glazed h .outer z c F G) :
    Polish h .outer z (c.editFace z .outer F) (c.editFace z .outer G) := by
  simp only [editFace_twist]
  apply polish_twist
  rintro (_|_) s
  · exact p
  · exact (lt_irrefl _ s).elim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
