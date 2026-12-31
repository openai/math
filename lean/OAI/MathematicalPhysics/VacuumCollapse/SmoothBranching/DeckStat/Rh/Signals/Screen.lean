module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals.Playback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickCrossWire

/-!
# Physical product reductions and the array vertex

Decompose a displayed scalar field as stem (primary wave) + crown
(secondary packets) + coda (paid remainder). Eliminate many product
terms physically, leaving three statistical tasks:

* crossing a stem with the opposite crown, in a symmetrized sum;
* two stem-stem conversions;
* stem times lightened coda.

This reduces our nonlinear calculus to the three tasks.

For use in all three tasks we build the weighted convolution
vertex, charged against the peak of one "rich" leg in an oriented
wiring. Then we do the tasks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix FilterAll Ultra.Auction

section

open scoped FastInstances Matrix ComplexConjugate
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat Stat.Rf Filter

local notation "N" => Freq.N

section
variable [Freq] {S : Session} {c : Grade} {u v : Stock Unit} {y z : Shot ℝ}

/-! ## Physical screen -/

abbrev Lit (S : Session) (y : Shot ℝ) (r : Hy ℝ) := ∀ᶠ ω in S.hp, Wide (y ω) r

namespace Lit
variable {r t : Hy ℝ}

lemma zero : Lit S 0 r := .of_forall fun _ => .zero
lemma add (h : Lit S y r) (k : Lit S z r) : Lit S (y+z) r :=
  (h.and k).mono fun _ p => p.1.add p.2
lemma trans (h : Lit S y r) (l : r ≲ₛ t) : Lit S y t :=
  h.mono fun _ g => g.trans l

lemma sum {I : Type} {s : Finset I} {f : I → Shot ℝ} (h : ∀ i ∈ s, Lit S (f i) r) :
    Lit S (∑ i ∈ s, f i) r :=
  Finset.sum_induction f (fun y => Lit S y r) (fun _ _ => add) zero h
end Lit

section
open scoped Ultra.Grow
omit [Freq]

lemma entry_join (b : Line) :
    entry (join.flip b) () () = convOp (pr () b) := by
  apply LinearMap.ext; intro a
  change pr () (join (inj () a) b) = _
  rw [join_pr,pr_inj]
  simp

lemma block_join {B : Budget} {a : Hy Line} {r : Hy ℝ}
    (h : OBd B 1 1 (convOp (pr () a)) r) : OBd B (vsob 0) (vsob 0) (join.flip a) r := by
  apply RBd.of_entry
  rintro ⟨⟩ ⟨⟩
  simpa only [sob_zero,entry_join]

lemma cross_bd {B : Budget} {f : Stage ℝ} {r : Hy ℝ} (hf : Smooth f)
    (h : ∀ x : Hy (V 3), ‖f x‖ ≲[B] r) :
    OBd B (vsob 0) (vsob 0) (join.flip (strip f)) r := by
  obtain ⟨C,g,_,p⟩ := GRel.uniform (R:=B.Bound) (fun _ => True)
    (fun x => ‖f x‖) (fun _ => r) (fun x _ => h x)
  refine block_join ?_
  refine ⟨C * |r|, ?_, by ugrow [g]⟩
  filter_upwards [p,hf.cd 1] with _ hp hc
  exact bd_mulOp (f:=fun x => f x) (Complex.continuous_ofReal.comp hc.continuous)
    (fun x => by simpa using hp x trivial)
end

variable {r t : Hy ℝ} {f g : Stage ℝ} [TorBoxAPI]

lemma wide_mul (h : Wide f r) (k : Wide g t) : Wide (f*g) (r*t) :=
  h.bilin k (ContinuousLinearMap.mul ℝ ℝ)

lemma Lit.mul (h : Lit S y r) (k : Lit S z t) : Lit S (y*z) (r*t) :=
  (h.and k).mono fun _ p => wide_mul p.1 p.2

omit [TorBoxAPI] in
lemma by_zero [Later] (h : Active f 1) (k : Sob subpow.Bound 0 f (N ^ (-1.54:ℝ)))
    (S : Session) : Paid S.s f :=
  ⟨h,save (h.lift (by linarith only [S.lower]) k (by aprice [])) (by aprice [S.upper])⟩

variable [Harmony] [Later]

omit [Later] in
lemma wide_zero (h : Wide f r) (k : Wide g t) {a : Hy ℝ}
    (e : Sob subpow.Bound 0 f a) : Sob subpow.Bound 0 (f*g) (t*a) :=
  of_strip (wide_mul h k).active.smooth
    (((cross_bd k.active.smooth k.bound).ap (sob_strip e)).congr
      (filter_all _ => (¡(strip_mul h.active.smooth k.active.smooth)).symm))

lemma weak_product (S : Session) (h : Paid S.s f) (k : Wide g 1)
    (l : Sob subpow.Little (S.s-1) g 1) : Paid (S.s-1) (f*g) := by
  have hw := h.wide (by linarith only [S.lower])
  have deep : Sob subpow.Little (-2) (g*f) (1*N⁻¹) :=
    l.tor_bilin (h.bill.mono sharp_le) (ContinuousLinearMap.mul ℝ ℝ)
      (by left; push_cast; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [S.lower])
  have r := (deep.congr (.of_forall (mul_comm ..))).raise (wide_zero hw k ((h.bill.lower (by linarith only [S.lower])).mono sharp_le))
    (show S.s-1 < 0 from by linarith only [S.upper])
  exact
    ⟨by simpa using (wide_mul hw k).active,
      by simpa using (r.little_mono sharp_le).bound⟩

omit [Harmony] [TorBoxAPI] in
lemma Lit.cheap (h : Lit S y r) (k : r ≺ₛ N⁻¹) : Dues S (S.s-1) y :=
  h.mono fun _ hw => ⟨hw.active.trans (by aprice [k]),
    (Sob.lower (save hw.active.sob_zero k) (by linarith only [S.upper]))⟩

omit [Harmony] [TorBoxAPI] in
lemma Lit.cheap_full (h : Lit S y (N ^ (-1.54:ℝ))) : Dues S S.s y :=
  h.mono fun _ hw => by_zero (hw.active.trans (by aprice [])) hw.active.sob_zero S

section
omit [TorBoxAPI] [Harmony] [Later]

def Low (S : Session) (y : Shot ℝ) :=
  ∀ᶠ ω in S.hp, Wide (y ω) 1 ∧ Sob subpow.Little (S.s-1) (y ω) 1

lemma Low.add (h : Low S y) (g : Low S z) : Low S (y+z) :=
  (h.and g).mono fun _ p => ⟨p.1.1.add p.2.1,p.1.2.add p.2.2⟩

lemma Lit.low (h : Lit S y r) (k : r ≺ₛ 1) : Low S y :=
  h.mono fun _ d => ⟨d.trans k.bound,
    (d.active.sob_zero.lower (by linarith only [S.upper])).trans_rel (.inr k)⟩
end

omit [Harmony] in
lemma Dues.low (h : Dues S S.s y) : Low S y :=
  h.mono fun _ g => ⟨g.wide (by linarith only [S.lower]),
    ((g.bill.mono sharp_le).lower (by linarith)).trans_rel (.inr (by aprice []))⟩

lemma Dues.weak (h : Dues S S.s y) (k : Low S z) : Dues S (S.s-1) (y*z) :=
  (h.and k).mono fun _ p => weak_product S p.1 p.2.1 p.2.2

lemma Dues.times (h : Dues S S.s y) (k : Lit S z N⁻¹) : Dues S S.s (y*z) := by
  filter_upwards [h,k] with _ g d
  have w := g.wide (by linarith only [S.lower])
  exact by_zero ((wide_mul w d).active.trans (by aprice []))
    ((wide_zero w d ((g.bill.mono sharp_le).lower (by linarith only [S.lower]))).trans
      (by aprice [])) S

abbrev stem (u : Stock Unit) := part u .a

abbrev second : Finset Grade := Finset.univ.erase .a

def crown (u : Stock Unit) := ∑ c ∈ second, part u c

omit [TorBoxAPI] [Harmony] [Later] in
lemma parts (u : Stock Unit) (y : Shot ℝ) :
    stem u + crown u + coda u y = y := by
  have p : stem u + crown u = ∑ c, part u c :=
    Finset.add_sum_erase _ (part u) (Finset.mem_univ Grade.a)
  rw [p,coda,add_sub_cancel]

variable [WickTheory] [MaskTheory]

namespace Packet
variable {a : Frame c Unit}

lemma solo_lit (h : Packet S c a) : Lit S (solo c a) (N ^ amp c) :=
  h.amplitude.mono fun _ p => p.map (ContinuousLinearMap.proj ())

lemma loud (h : Packet S c a) : Lit S (solo c a) 1 :=
  h.solo_lit.trans (by aprice [(amp_le (c:=c)).1])

lemma lit_glint (h : Packet S c a) : Lit S (glint (solo c a)) (N ^ lightAmp c) := by
  filter_upwards [h.light] with ω k
  change Wide (lighter (exitField (sing c a ω))) _
  simp only [light_exit]
  exact k.map (ContinuousLinearMap.proj ())

lemma low (h : Packet S c a) : Low S (solo c a) := by
  filter_upwards [h.loud,h.sob (d:=S.s-1) (by linarith only [S.lower])] with _ p q
  exact ⟨p,(q.map (ContinuousLinearMap.proj ())).trans_rel
    (.inr (by aprice [S.upper,(amp_le (c:=c)).1]))⟩
end Packet

namespace Pack

lemma lower (h : Pack S u) : Lit S (crown u) (N ^ (-0.73:ℝ)) :=
  Lit.sum fun c hc => (h.packet c).solo_lit.trans
    (by aprice [amp_le.2 (Finset.mem_erase.mp hc).1])

lemma glow (h : Pack S u) : Lit S (glint (crown u)) (N ^ (-1.73:ℝ)) := by
  rw [crown,map_sum]
  exact Lit.sum fun c hc => (h.packet c).lit_glint.trans
    (by aprice [(lighting c).2.2 (Finset.mem_erase.mp hc).1])
end Pack

namespace Cast
lemma both (h : Cast S u y) : Low S (stem u + crown u) :=
  (h.packet .a).low.add (Lit.low h.toPack.lower (by aprice []))

lemma low (h : Cast S u y) : Low S y :=
  parts u y ▸ (h.both.add h.dues.low : Low S (stem u + crown u + coda u y))

lemma beat (h : Cast S u y) (g : Cast S v z) :
    Dues S (S.s-1) (y*z - stem u * stem v -
      (stem u * crown v + stem v * crown u)) := by
  have p := ((h.dues.weak g.low).add (g.dues.weak h.both)).add
    (Lit.cheap (Lit.mul h.toPack.lower g.toPack.lower) (by aprice []))
  have ey : coda u y = y - (stem u + crown u) := eq_sub_of_add_eq' (parts ..)
  have ez : coda v z = z - (stem v + crown v) := eq_sub_of_add_eq' (parts ..)
  rw [ey,ez] at p
  convert p using 1
  ring

lemma gleam (h : Cast S u y) (g : Cast S v z) :
    Dues S S.s (y * glint z - stem u * glint (stem v) - stem u * glint (coda v z)) := by
  have w : Lit S (glint z) N⁻¹ := g.bounds.mono fun _ p => p.2
  have p := (h.dues.times w).add
    (Lit.cheap_full (Lit.trans (Lit.mul h.toPack.lower w) (by aprice [])))
  have l : Lit S (stem u) 1 := (h.packet .a).loud
  have q := p.add (Lit.cheap_full (Lit.trans (Lit.mul l g.toPack.glow) (by aprice [])))
  convert q using 1
  rw [show coda u y = y - (stem u + crown u) from eq_sub_of_add_eq' (parts ..),
    show coda v z = z - (stem v + crown v) from eq_sub_of_add_eq' (parts ..),
    map_sub,map_add]
  ring
end Cast

end

/-! ## Convolution vertex -/

abbrev Node := Idx Unit
abbrev Coat := Node → ℝ
abbrev Fork := FireMap Node Node Node

/-- Weight inputs *after* roof cutoff (so vertex agrees with its joint,
the tensor of its matrix entries). -/
def capIn (r : ℝ) (a : Coat) : FOp 3 Unit Unit :=
  (dress a).comp (projOp (roof r))

/-- Join two capped inputs, with weights at all three legs. -/
def mix (r : ℝ) (a b c : Coat) : Fork :=
  LinearMap.compr₂ (join.compl₁₂ (capIn r a) (capIn r b)) (dress c)

lemma mix_eq (r : ℝ) (a b c : Coat) (u v : Line) :
    mix r a b c u v = dress c (join (capIn r a u) (capIn r b v)) := rfl

def fuse (l k : Node) : Node := (l.1+k.1,())

lemma roof_finite (r : ℝ) : (roof (I:=Unit) r).Finite := by
  classical
  let u : Line := (roof r).indicator 1
  have h : FinSupp u := (band_of (fun k hk => Set.indicator_of_notMem hk _)).fin
  exact h.subset (fun k hk => show u k ≠ 0 by simp [u,hk])

section
variable (r : ℝ) (a b c : Coat)

lemma dress_apply (u : Line) (k : Node) : dress a u k = (a k : ℂ) * u k := rfl

lemma cap_supp (u) : Supported (roof r) (capIn r a u) :=
  fun k hk => by rw [capIn, LinearMap.comp_apply,dress_apply,supported_projOp _ _ k hk,mul_zero]

lemma mix_cap (u v) :
    mix r a b c (projOp (roof r) u) (projOp (roof r) v) = mix r a b c u v := by
  simp [mix_eq,capIn]

lemma fire_mix : fire (joint (mix r a b c)) = mix r a b c :=
  fire_joint (mix_cap r a b c) (roof_finite _) (roof_finite _)

lemma box_mix : Boxed (joint (mix r a b c)) := by
  have f := roof_finite r
  refine ⟨_,_, f.prod f, f.image2 fuse f, .mk (inSupp_joint (mix_cap r a b c)) (outSupp_joint ?_)⟩
  intro u v o ho
  rw [mix_eq,dress_apply,join_eq]
  apply mul_eq_zero_of_right
  refine (congrArg freqSum ?_).trans (map_zero _)
  funext l
  by_cases h : (l,()) ∈ roof r
  · have g : (o.1-l,()) ∉ roof r := fun k => ho ⟨_,h,_,k,by simp [fuse]⟩
    rw [cap_supp _ _ _ _ g, zero_mul]; rfl
  · rw [cap_supp _ _ _ _ h, mul_zero]; rfl

lemma cap_unit (l k : Node) (h : capIn r a (unit l) k ≠ 0) :
    k = l ∧ capIn r a (unit l) k = a l := by
  classical
  simp only [capIn,LinearMap.comp_apply,dress_apply,projOp_apply,unit_apply] at *
  split_ifs at h <;> simp_all

lemma live (l k o : Node) (h : mat (joint (mix r a b c)) o (l,k) ≠ 0) :
    o = fuse l k ∧ ‖mat (joint (mix r a b c)) o (l,k)‖ = |a l * b k * c o| := by
  let t (i : Λ 3) := capIn r b (unit k) (o.1-i,()) * capIn r a (unit l) (i,())
  have e : mat (joint (mix r a b c)) o (l,k) = (c o : ℂ) * t l.1 := by
    rw [mat_joint,mix_eq,dress_apply,join_eq]
    apply congrArg
    refine freqSum_eq_of_hasSum (hasSum_single (f:=t) _ (fun i hi => ?_))
    exact mul_eq_zero_of_right _ (by
      by_contra hn; exact hi (congrArg Prod.fst (cap_unit _ _ _ _ hn).1))
  rw [e] at h ⊢
  obtain ⟨hb,ha⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2
  have p := cap_unit _ _ _ _ hb
  refine ⟨by rw [← p.1]; simp [fuse],?_⟩
  unfold t; rw [p.2,(cap_unit _ _ _ _ ha).2]
  simp [abs_mul,mul_comm,mul_left_comm]

end

/-- Schur with deterministic output (per column) and density, injected
on each row. -/
lemma rich_bd {X Y K : Type} {T : Op X Y} {ρ : Arr K} {C : ℝ}
    (hm : Maps 1 1 T) (hρ : Ball 1 ρ C)
    (dst : X → Y) (tag : Y → X → K)
    (hinj : ∀ y x x', dst x = y → dst x' = y → tag y x = tag y x' → x = x')
    (h : ∀ y x, mat T y x ≠ 0 → dst x = y ∧ ‖mat T y x‖ ≤ ‖ρ (tag y x)‖) :
    Bd 1 1 T C := by
  classical
  let a y x := if dst x = y then ‖ρ (tag y x)‖^2 else 0
  let b y x : ℝ := if dst x = y then 1 else 0
  apply Bd.of_test hm.byRows
  refine TestBd.of_schur_one (m:=fun y x => ‖mat T y x‖) ?_ (fun _ _ => le_rfl)
  rw [← Real.sqrt_sq hρ.nonneg, ← mul_one (Real.sqrt _), ← Real.sqrt_one]
  have pa y x : 0 ≤ a y x := by unfold a; split <;> positivity
  have pb y x : 0 ≤ b y x := by unfold b; split <;> positivity
  refine Schur.of_factor (fun _ _ => norm_nonneg _) pa pb ?_ (sq_nonneg _) zero_le_one ?_ ?_
  · intro y x
    by_cases he : mat T y x = 0
    · simpa [he] using mul_nonneg (pa y x) (pb y x)
    · obtain ⟨d,l⟩ := h y x he
      simpa [a,b,d] using pow_le_pow_left₀ (norm_nonneg _) l 2
  · intro y p
    let q := p.filter fun x => dst x = y
    have e : Set.InjOn (tag y) (q : Set X) :=
      fun _ hx _ hx' => hinj y _ _ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
    unfold a
    rw [← Finset.sum_filter, ← Finset.sum_image (f:=fun k => ‖ρ k‖^2) e]
    simpa using hρ.bound (q.image (tag y))
  · intro x s
    simp [b]; split <;> simp

/-- The rich leg of the vertex (must be in the majority orientation;
one of the other legs must be the minority). -/
inductive Leg | left | right | out

def Leg.pick (w : Leg) (l k o : Node) :=
  match w with | .left => l | .right => k | .out => o

def Leg.Rich (w : Leg) (x y z : Bool) :=
  match w with
  | .left => y ≠ z
  | .right => x ≠ z
  | .out => x ≠ y

def pry (o l : Node) : Node := (o.1-l.1,())

lemma pry_l (l k) : pry (fuse l k) k = l := by simp [pry,fuse]
lemma pry_r (l k) : pry (fuse l k) l = k := by simp [pry,fuse]
lemma seat_l (o k) : fuse (pry o k) k = o := by simp [pry,fuse]
lemma seat_r (o l) : fuse l (pry o l) = o := by simp [pry,fuse]

lemma pick_inj {w : Leg} {l l' k k' o o' : Node} (h : fuse l k = o) (h' : fuse l' k' = o')
    (he : w.pick l k o = w.pick l' k' o')
    (leg : (w ≠ .left ∧ l = l') ∨ (w ≠ .right ∧ k = k') ∨ (w ≠ .out ∧ o = o')) :
    l = l' ∧ k = k' ∧ o = o' := by
  have hl := h ▸ pry_l l k
  have hl' := h' ▸ pry_l l' k'
  have hr := h ▸ pry_r l k
  have hr' := h' ▸ pry_r l' k'
  cases w <;> simp only [Leg.pick] at he <;> grind

lemma rich_mix {w : Leg} {a b c : Coat} {ρ : Line} {C : ℝ} (r : ℝ)
    (hρ : Ball 1 ρ C)
    (h : ∀ l k o, fuse l k = o → |a l * b k * c o| ≤ ‖ρ (w.pick l k o)‖) :
    let T := joint (mix r a b c)
    (w ≠ .out → Bd 1 1 T C) ∧ (w ≠ .left → Bd 1 1 (rotL T) C) ∧
    (w ≠ .right → Bd 1 1 (rotR T) C) := by
  intro T
  have box : Boxed T := box_mix ..
  have d (l k o) (ne : mat T o (l,k) ≠ 0) :
      o = fuse l k ∧ ‖mat T o (l,k)‖ ≤ ‖ρ (w.pick l k o)‖ := by
    obtain ⟨e,g⟩ := live _ _ _ _ l k o ne
    exact ⟨e,g.le.trans (h _ _ _ e.symm)⟩
  refine ⟨fun hw => ?_,fun hw => ?_,fun hw => ?_⟩
  · refine rich_bd (box.maps_all ..) hρ (fun p => fuse p.1 p.2)
      (fun o p => w.pick p.1 p.2 o) ?_ (fun o p ne => ⟨(d _ _ _ ne).1.symm,(d _ _ _ ne).2⟩)
    intro o p q e e' he
    obtain ⟨r,s,_⟩ := pick_inj e e' he (.inr (.inr ⟨hw,rfl⟩))
    exact Prod.ext r s
  · refine rich_bd ((boxed_rotL box).maps_all ..) hρ (fun p => pry p.2 p.1)
      (fun l p => w.pick l p.1 p.2) ?_ ?_
    · intro l p q e e' he
      obtain ⟨_,r,s⟩ := pick_inj (e ▸ seat_l _ _) (e' ▸ seat_l _ _) he (.inl ⟨hw,rfl⟩)
      exact Prod.ext r s
    · intro l p
      rw [mat_rotL]
      intro ne
      obtain ⟨e,g⟩ := d _ _ _ ne
      exact ⟨by rw [e,pry_l],g⟩
  · refine rich_bd ((boxed_rotR box).maps_all ..) hρ (fun p => pry p.1 p.2)
      (fun k p => w.pick p.2 k p.1) ?_ ?_
    · intro k p q e e' he
      obtain ⟨s,_,r⟩ := pick_inj (e ▸ seat_r _ _) (e' ▸ seat_r _ _) he (.inr (.inl ⟨hw,rfl⟩))
      exact Prod.ext r s
    · intro k p
      rw [mat_rotR]
      intro ne
      obtain ⟨e,g⟩ := d _ _ _ ne
      exact ⟨by rw [e,pry_r],g⟩

variable [MaskTheory] {w : Leg} {x y z : Bool} {B : Budget} {D : Hy ℝ}
  {a b c : Hy Coat}

lemma vertex_by {T : Hy (FVertex Unit Unit Unit)}
    (hw : w.Rich x y z) (hm : Ev (Maps 1 1 T))
    (ho : w ≠ .out → OBd B 1 1 T D)
    (hl : w ≠ .left → OBd B 1 1 (rotL T) D)
    (hr : w ≠ .right → OBd B 1 1 (rotR T) D) :
    VertexOBd B x y z T D := by
  cases x <;> cases y <;> cases z
  · cases w <;> exact (hw rfl).elim
  · exact .of_fwd (ho (by rintro rfl; exact hw rfl))
  · exact .of_right (hr (by rintro rfl; exact hw rfl)) hm
  · exact (VertexOBd.of_left (hl (by rintro rfl; exact hw rfl)) hm).flip
  · exact .of_left (hl (by rintro rfl; exact hw rfl)) hm
  · exact (VertexOBd.of_right (hr (by rintro rfl; exact hw rfl)) hm).flip
  · exact (VertexOBd.of_fwd (ho (by rintro rfl; exact hw rfl))).flip
  · cases w <;> exact (hw rfl).elim

variable [Freq]

lemma vertex {s q : ℝ} (hw : w.Rich x y z) (hs : 0 < s)
    (h : ∀ l k o : Hy Node, Ev (fuse l k = o) →
      a l * b k * c o ≲[B] D * peak s q (w.pick l k o)) :
    VertexOBd B x y z (joint (mix N a b c)) D := by
  obtain ⟨C,g,hc,u⟩ := GRel.uniform (R:=B.Bound)
    (fun p : Node × Node × Node => fuse p.1 p.2.1 = p.2.2)
    (fun p => a p.1 * b p.2.1 * c p.2.2)
    (fun p => D * peak s q (w.pick p.1 p.2.1 p.2.2)) (fun _ e => h _ _ _ e)
  let ρ : Hy Line := fun k => (C * (D * peak s q k) : ℝ)
  have he : Ev (∀ l k o, fuse l k = o → |a l * b k * c o| ≤ ‖ρ (w.pick l k o)‖) := by
    filter_upwards [u,hc] with _ p pos
    intro l k o f
    unfold ρ
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul C,abs_of_pos pos]
    exact p (l,k,o) f
  obtain ⟨d,v,e⟩ : OBall B 1 ρ D :=
    pay_peak hs q (fun k => by
      unfold ρ
      simp only [Complex.norm_real, Real.norm_eq_abs]
      fgrow [g])
  refine vertex_by hw (.of_forall ((box_mix ..).maps_all ..))
    (fun ne => ⟨_,filter_all _ => (rich_mix _ ¡v ¡he).1 ne,e⟩)
    (fun ne => ⟨_,filter_all _ => (rich_mix _ ¡v ¡he).2.1 ne,e⟩)
    (fun ne => ⟨_,filter_all _ => (rich_mix _ ¡v ¡he).2.2 ne,e⟩)

/-! ## Charge a mixed wire -/

variable {P Q L R O J : Hy Type} [∀ [UIdx], Fintype J]

section
omit [Freq] [MaskTheory]

lemma dress_dress (a b : Coat) (u) :
    dress a (dress b u) = dress (a * b) u := by
  funext k
  simp [dress_apply,mul_assoc]

lemma dress_one (u : Line) : dress 1 u = u := by
  funext k; simp [dress_apply]

lemma cap_dress (r : ℝ) (a b) (u : Line) :
    capIn r a (dress b u) = capIn r (a*b) u := by
  classical
  funext k
  simp only [capIn,LinearMap.comp_apply,dress_apply,projOp_apply]
  split <;> simp [mul_assoc]

abbrev shift (d : ℝ) : Coat := fun k => height k ^ d

lemma rise_dress (d) (c) (u : Line) :
    rise d (dress c u) = dress (shift d * c) u :=
  dress_dress ..
end

abbrev Cable (L R O J : Hy Type) := Family (Wire L R O J)

variable {W : Cable L R O J}

/-- Cook a wire in the mix, with weights at right and output. -/
def cook [UIdx] {P Q L R O J : Type} [Fintype J] (W : Wire L R O J) (b c : Coat)
    (F : P → L → Line) (G : Q → R → Line) : P × Q → O → Line :=
  fun p => W.run (fun l k => mix N 1 b c (F p.1 l) (G p.2 k))

variable {F : Pad P L Unit} {G : Pad Q R Unit}
  {m : Family (Mask L)} {n : Family (Mask R)} {r : Family (Mask O)}
  {t t' t'' : Rate} {s q : ℝ}

omit [MaskTheory] in
lemma shift_cook (d : ℝ) :
    Ev (∀ p i, rise d (cook W b c F G p i) = cook W b (shift d * c) F G p i) :=
  .of_forall (by simp [cook,Wire.run,mix_eq,rise_dress])

/-- Vertex payment criterion (one side merely Cost). -/
def Ticket (B : Budget) (w : Leg) (s q : ℝ) (t : Rate) (b c : Hy Coat) (D : Hy ℝ) :=
  ∀ (l k o : Hy Node), Ev (fuse l k = o) →
    ∀ u : Hy ℝ, Allows B t l u →
      u * b k * c o ≲[B] D * peak s q (w.pick l k o)

lemma Ink.cook_cost (hf : Ink B m x F t) (ht : t.lo ≤ t.hi)
    {C : Hy ℝ} (hg : Cost B n y G C)
    (orient : Ev (W.Oriented m n r x y))
    (rich : w.Rich (!x) (!y) z) (hs : 0 < s)
    (pay : Ticket B w s q t b c D) :
    Cost B r z (cook W b c F G) (D*C) := by
  obtain ⟨a,U,u,h,e⟩ := hf.envelope ht
  have v : VertexOBd B (!x) (!y) z (joint (mix N a b c)) D :=
    vertex rich hs (fun l k o p => pay l k o p _ (u l))
  have g := ((h.restrict (fun p : P × Q => p.1)).open_).wire
    ((hg.restrict (fun p => p.2)).open_) v orient
  simp only [mul_one,fire_mix] at g
  unfold Cost
  refine g.congr ?_
  filter_upwards [e] with _ he
  simp [cook,mix_eq, ← he, cap_dress]

/-- Payment criterion when both inputs have ink. -/
def Ticket₂ (B : Budget) (w : Leg) (s q : ℝ) (t t' t'' : Rate) (b c : Hy Coat) :=
  ∀ (d : ℝ) (l k o : Hy Node), Ev (fuse l k = o) →
    ∀ u v : Hy ℝ, Allows B t l u → Allows B t' k v →
      u * (b k * v) * (height o ^ d * c o) ≲[B]
        N ^ t''.price d * peak s q (w.pick l k o)

lemma Ink.cook_two (hf : Ink B m x F t) (ht : t.lo ≤ t.hi)
    (hg : Ink B n y G t') (ht' : t'.lo ≤ t'.hi)
    (orient : Ev (W.Oriented m n r x y))
    (rich : w.Rich (!x) (!y) z) (hs : 0 < s)
    (pay : Ticket₂ B w s q t t' t'' b c) :
    Ink B r z (cook W b c F G) t'' := by
  obtain ⟨a,V,v,h,e⟩ := hg.envelope ht'
  intro d
  have p : Ticket B w s q t (b*a) (shift d*c) (N ^ t''.price d) :=
    fun l k o f u g => pay d l k o f u _ g (v k)
  have g := hf.cook_cost ht h orient rich hs p
  simp only [mul_one] at g
  refine g.congr ?_
  filter_upwards [e,shift_cook (W:=W) (b:=b) (c:=c) (F:=F) (G:=G) d] with _ he hs
  funext j i
  rw [hs]
  simp [cook,mix_eq, ← he, cap_dress]

/-! ## Ticket prices -/

omit [MaskTheory]
variable {l k o : Hy Node} {u v : Hy ℝ}

/-- Allow upward shifts at rate-one slope. -/
def Runway (B : Budget) (l : Hy Node) (u : Hy ℝ) (e : ℝ) :=
  ∀ d : ℝ, 0 ≤ d → height l ^ d * u ≲[B] N ^ (e + d)

lemma Allows.left (h : Allows B lineA l u) (d : ℝ) :
    height l ^ d * u ≲[B] N ^ (-1.5 + d) := by simpa [priceA] using h d

lemma Allows.runway (h : Allows B lineA l u) : Runway B l u (-1.5) :=
  fun d _ => h.left d

lemma Allows.launch (h : Allows B lineA l u) (r : ℝ) :
    Runway B l (height l ^ r * u) (-1.5+r) := by
  intro d _
  aprice [h.left (r+d)]

omit [Freq] in
lemma triangle (h : Ev (fuse l k = o)) :
    Ev (height o ≤ height l + height k ∧ height l ≤ height o + height k) := by
  filter_upwards [h] with _ e
  have p : freq o.1 = freq l.1 + freq k.1 := by rw [← e]; exact freq_add ..
  unfold height
  refine ⟨by rw [p]; exact brk_add_le .., ?_⟩
  simpa [p,brk_neg] using brk_add_le (freq o.1) (-freq k.1)

lemma Runway.fuse_out {e f : ℝ} (h : Runway B l u e) (g : Runway B k v f)
    (p : Ev (fuse l k = o)) : Runway B o (u*v) (e+f) := by
  intro d hd
  aprice [triangle p,hd,h d hd,g d hd,h 0 le_rfl,g 0 le_rfl]

lemma Runway.take {e : ℝ} (h : Runway B o u e) (d : ℝ) :
    height o ^ d * u ≲[B] N ^ (e + max 0 d) := by
  aprice [h _ (le_max_left 0 d)]

/-- Crown line rates eligible for white wirings with A. -/
structure Eligible (r : Rate) : Prop where
  ok : r.lo ≤ r.hi
  hi : r.hi = 1
  center : r.center ≤ 1
  fee : r.fee + (1.5-r.center) ≤ -0.73

def crossfade : Rate := ⟨0,1,0,-1.5-0.73⟩

lemma Eligible.launch (e : Eligible t) (h : Allows B t k v) (f : ℝ) (hf : |f| ≤ 0.25) :
    Runway B k (height k ^ (1.5+f) * v) (-0.73+f) := by
  intro d hd
  have h' := h (1.5+f+d)
  rw [Rate.above e.ok (by linarith only [abs_le.mp hf, hd, e.center]),e.hi] at h'
  have g : height k ^ (1.5+f+d) * v ≲[B] N ^ (-0.73+f+d) :=
    h'.trans (B.of_bound (.of_le
      (n_rate.1.mono fun h => Real.rpow_nonneg h.le _)
      ((show Ev (1 ≤ N) from by aprice []).mono fun h => Real.rpow_le_rpow_of_exponent_le h
        (by linarith only [e.fee]))))
  aprice [g]

lemma cross_ticket (e : Eligible t) :
    Ticket₂ B .right 0.25 1 lineA t crossfade 1 1 := by
  intro d l k o p u v hu hv
  refine peak_try _ _ k (fun f hf => ?_) (by norm_num)
  have h := (hu.runway.fuse_out (e.launch hv f hf) p).take d
  simp only [Pi.one_apply,crossfade,Rate.price]
  aprice [h]

lemma bus_ticket : Ticket B .left 0.25 1 lineA 1 1 1 := by
  intro l k o _ u hu
  refine peak_try _ _ l (fun f _ => ?_) (by norm_num)
  simp only [Pi.one_apply]
  aprice [hu.left (1.5+f)]

/-- Bracket cutoff: `short` is low, `middle` here keeps the middle band
(stopping at the roof). -/
def short (r : ℝ) : Coat := fun o => if height o < r ^ (0.46:ℝ) then 1 else 0

def topHat (r : ℝ) : Coat := fun o => if height o ≤ r^2/2 then 1 else 0

def middle (r : ℝ) : Coat := topHat r * (1 - short r)

def side (d : ℝ) := max (0.46*d) d

def bass (j : ℝ) : Rate := ⟨0,0.46,0,-1.5-j⟩

lemma short_range : Ev (short N o = 0 ∨ short N o = 1 ∧ height o < N ^ (0.46:ℝ)) :=
  .of_forall (by intro; unfold short; split <;> simp_all)

lemma middle_range : Ev (middle N o = 0 ∨ middle N o = 1 ∧ N ^ (0.46:ℝ) ≤ height o) :=
  .of_forall (by
    intro; simp only [middle,topHat,short,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
    split_ifs <;> simp_all)

lemma short_price (d : ℝ) :
    height o ^ d * short N o ≲[B] N ^ max 0 (0.46*d) := by
  refine .of_abs_le ?_
  filter_upwards [short_range (o:=o), n_rate.1, (show Ev (1 ≤ N) from by aprice [])] with _ h p g
  rcases h with h | ⟨h,k⟩
  · rw [h,mul_zero,abs_zero]; positivity
  rw [h,mul_one,abs_of_pos (Real.rpow_pos_of_pos (height_pos _) _)]
  apply le_trans _ (le_abs_self _)
  rcases le_total d 0 with l|l
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (height_min _) l).trans
      (Real.one_le_rpow g (le_max_left ..))
  · rw [max_eq_right (mul_nonneg (by norm_num) l),Real.rpow_mul p.le]
    exact Real.rpow_le_rpow (height_pos _).le k.le l

lemma middle_price (d : ℝ) :
    height o ^ (d - max 0 d) * middle N o ≲[B] N ^ (side d - max 0 d) := by
  refine .of_abs_le ?_
  filter_upwards [middle_range (o:=o), n_rate.1] with _ h p
  rcases h with h | ⟨h,k⟩
  · rw [h,mul_zero,abs_zero]; positivity
  rw [h,mul_one,abs_of_pos (Real.rpow_pos_of_pos (height_pos _) _)]
  apply le_trans _ (le_abs_self _)
  unfold side
  rcases le_total d 0 with l|l
  · rw [max_eq_left l,max_eq_left (by linarith),sub_zero,sub_zero,Real.rpow_mul p.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) k l
  · rw [max_eq_right l,max_eq_right (by linarith),sub_self,Real.rpow_zero,Real.rpow_zero]

lemma bass_ticket (j : ℝ) :
    Ticket₂ B .right 0.25 1 lineA lineA (bass j) (shift (-j)) (short N) := by
  intro d l k o p u v hu hv
  refine peak_try _ _ k (fun f hf => ?_) (by norm_num)
  simp only [bass, Rate.price, shift, sub_zero, zero_mul]
  have s : height o ^ d * short N o ≲[B] N ^ (max 0 (0.46*d)) :=
    short_price d
  aprice [s,hu.left 0,hv.left (1.5+f-j)]

lemma Runway.band {e : ℝ} (h : Runway B o u e) (d : ℝ) (a : ℝ) (ha : 0 ≤ a) :
    height o ^ (d+a) * middle N o * u ≲[B] N ^ (e + side d + a) := by
  have p := h (max 0 d + a) (add_nonneg (le_max_left ..) ha)
  have g : height o ^ (d - max 0 d) * middle N o ≲[B] N ^ (side d - max 0 d) :=
    middle_price d
  aprice [p,g]

lemma band_ticket {j : ℝ} (hj : 0 ≤ j) (i t z : Bool) :
    Ticket₂ B (if i=t then .right else .out) 0.25 1 lineA lineA (line .z (i,t) z)
      (shift (-j)) (shift (j-1) * middle N) := by
  simp only [line]
  split
  · intro d l k o p u v hu hv
    refine peak_try _ _ k (fun f hf => ?_) (by norm_num)
    have h := (hu.runway.fuse_out (hv.launch (1.5+f-j)) p).band (d-1) j hj
    unfold side at h
    simp only [Pi.mul_apply,shift,Rate.price]
    aprice [h]
  · intro d l k o p u v hu hv
    refine peak_try _ _ o (fun f hf => ?_) (by norm_num)
    have h := (hu.runway.fuse_out (hv.launch (-j)) p).band d (0.5+f+j)
      (by linarith only [abs_le.mp hf,hj])
    unfold side at h
    simp only [Pi.mul_apply,shift,Rate.price]
    aprice [h]

/-- Caper base: smoothing a paid coda at frequencies ≤N^.6. -/
def syrup (s r : ℝ) : Coat :=
  fun k => if height k ≤ r ^ (0.6:ℝ) then height k ^ (-1-s) else 0

/-- The output frequency still enjoys every A rate, even at low
frequencies created by adding the two inputs, since in that case
A started very low. -/
lemma near_step (p : Ev (fuse l k = o)) (h : Allows B lineA l u)
    (e : Ev (height k ≤ N ^ (0.6:ℝ))) (d : ℝ) :
    height o ^ d * u ≲[B] N ^ (-1.5+d) := by
  rcases (show height o ≐[B] height l ∨
      (height l ≲[B] N^(0.6:ℝ) ∧ height o ≲[B] N^(0.6:ℝ)) from by
      aprice [triangle p,e]) with k|⟨m,n⟩
  · aprice [k,h.left d]
  rcases le_total 0 d with g|g
  · aprice [g,n,h.left 0]
  · have p : height l ^ 3 ≲[B] N^2 * height o := by aprice [m]
    have q : (height l ^ 3)^(-d) ≲[B] (N^2 * height o)^(-d) := by aprice [g,p]
    aprice [q,h.left (3*d)]

lemma syrup_ticket (S : Session) (d : ℝ) :
    Ticket B .right 0.002 0 lineA (syrup S.s N) (shift d * topHat N) (N ^ (-1.5+d)) := by
  intro l k o p u h
  by_cases g : Ev (height k ≤ N ^ (0.6:ℝ))
  · refine peak_try _ _ k (fun f hf => ?_) (by norm_num)
    have cheap : height k ^ (1.5+f) * syrup S.s N k ≲[B] 1 := by
      refine .of_abs_le ?_
      filter_upwards [g] with _ hk
      unfold syrup
      rw [ite_eq_left hk, ← Real.rpow_add (height_pos _),
        abs_of_pos (Real.rpow_pos_of_pos (height_pos _) _), abs_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos (height_min _)
        (by linarith only [abs_le.mp hf,S.lower])
    have t : topHat N o ≲[B] 1 :=
      .of_abs_le (.of_forall (by intro; unfold topHat; split <;> simp))
    simp only [Pi.mul_apply,shift]
    aprice [near_step p h g d,cheap,t]
  · have z : Ev (syrup S.s N k = 0) := (ev_not.mpr g).mono (fun q => ite_eq_right q)
    aprice [z]

end

/-!
# Duet and syrup

A against A, with outer or inner gain: center and split at
$N^{0.46}$. Low centered frequencies pay by a valley price plus
Wick. Keep middle frequencies as a quiet Z; the price there permits
different masks on the two noises. The levels above the roof are
automatic at this precision.

Also blend A with the smoother of the final physical error, a
toss-dependent parameter. Here split the latter at $N^{0.6}$;
high frequencies pay directly in physical space. Keep low
frequencies as a quiet V1. The open price covers an oversized
parameter ball; we also have to show that the *actual* slot hits
a sharp HS price (Thin), for insertion against another A. Freeze
the parameter and use the same vertex calculation, with the full
price of the actual parameter.

Finally A against secondary: cover contractions by Wick; V1
insertion by sharp vertex; leave bad H1/H3-head contractions
for Checkout. Deliver scalar interactions.
-/

open scoped FastInstances Matrix ComplexConjugate
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat Stat.Rf Filter

local notation "N" => Freq.N

section
/-! ## Elementary wardrobe -/

abbrev TrueLine (u : Line) := vflipConj u = u

lemma dress_mirror {a : Coat} (h : ∀ k : Node, a (-k.1,()) = a k) :
    Mirror (dress a) := by
  intro u hu
  funext k
  rw [vflipConj_apply,dress_apply,dress_apply,h,map_mul,Complex.conj_ofReal,
    ← vflipConj_apply,hu]

lemma shift_mirror (d) : Mirror (rise (I:=Unit) d) :=
  dress_mirror (a:=shift d) (by simp [shift,height,brk_neg])

set_option backward.isDefEq.respectTransparency false in
lemma dress_hat (r : ℝ) :
    dress (topHat r) = projOp (roof r) := by
  classical
  apply LinearMap.ext
  intro u
  funext k
  simp only [dress_apply,topHat,height,projOp_apply,roof,mem_fball]
  split <;> simp

lemma mix_roof {r : ℝ} (b c : Coat) {u v : Line} (hu : Supported (roof r) u)
    (hv : Supported (roof r) v) :
    mix r 1 b c u v = dress c (join u (dress b v)) := by
  simp [mix_eq,capIn,projOp_eq _ hu,projOp_eq _ hv,dress_one]

variable [Freq] {S : Session} {a b : Frame .a Unit} {u v : Stock Unit}
  {P Q : Hy Type} {F : Pad P NoiseSlot Unit} {G : Pad Q NoiseSlot Unit}

lemma Cell.lane (h : Cell .a F) (i) :
    Ink sharp (mask i) (!i) F lineA :=
  h.ink (y:=i) (x:=!i) (by cases i <;> simp [Grade.Need])

omit [Freq] in
lemma zip_white {L R : Hy Type} :
    Ev ((Wire.zip (I:=L) (J:=R)).Oriented (mask false) (mask false) (mask false) true true) := by
  refine .of_forall ?_
  intro
  convert Wire.zip_oriented _ _ _ _ using 1
  exact Mask.ext fun _ _ => rfl

/-! ## Centered duet -/

def chord (j : ℝ) (c : Hy Coat) (a b : Frame .a Unit) : Frame .z Unit :=
  fun ω => fun i => dress c (join (a ω i.1) (rise (-j) (b ω i.2)))

lemma duet_sample (hf : Cell .a F) (hg : Cell .a G)
    (f : Sample S F a) (g : Sample S G b) (j : ℝ) (c : Hy Coat) :
    Sample S (cook Wire.zip (shift (-j)) c F G) (chord j c a b) := by
  filter_upwards [f,g] with _ h k
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨(p,q), ?_⟩
  filter_upwards [hf.supp,hg.supp,hp,hq] with _ f g x y
  funext i
  simp only [cook,Wire.zip_run]
  rw [mix_roof _ _ (f _ _) (g _ _),chord, x, y]
  rfl

abbrev measureCoat (j : ℝ) : Hy Coat := shift (j-1) * middle N

variable {j : ℝ}

set_option backward.isDefEq.respectTransparency false in
lemma duet_cell [MaskTheory] [Later] (hf : Cell .a F) (hg : Cell .a G)
    (hj : 0 ≤ j) :
    Cell .z (cook Wire.zip (shift (-j)) (measureCoat j) F G) where
  real := by
    filter_upwards [hf.real,hg.real,hf.supp,hg.supp] with _ f g p q
    intro _ _
    unfold cook
    erw [Wire.zip_run]
    dsimp only
    rw [mix_roof _ _ (p _ _) (q _ _)]
    refine dress_mirror ?_ _ ?_
    · intro k
      simp [measureCoat,middle,shift,short,topHat,height,brk_neg]
    rw [join_real,f]
    exact congrArg _ (shift_mirror _ _ (g ..))
  supp := by
    refine .of_forall ?_
    intro _ _ _ k hk
    change ¬ height k ≤ N^2/2 at hk
    unfold cook
    erw [Wire.zip_run]
    simp [mix_eq,dress_apply,measureCoat,middle,topHat,hk]
  ink := by
    rintro ⟨i,t⟩ z need
    apply Ink.mono _ (show sharp ≤ subpow from sharp_le)
    refine (hf.lane i).cook_two le_rfl (hg.lane t) le_rfl
      (.of_forall (Wire.zip_oriented ..)) ?_ (by norm_num) (band_ticket hj i t z)
    change i ≠ z ∨ t ≠ z at need
    simp only [Bool.not_not]
    split
    · change i ≠ z; grind
    · assumption

lemma duet_packet [MaskTheory] [Later] (ha : Packet S .a a) (hb : Packet S .a b)
    (hj : 0 ≤ j) :
    Packet S .z (chord j (measureCoat j) a b) := by
  obtain ⟨_,_,f,p⟩ := ha
  obtain ⟨_,_,g,q⟩ := hb
  exact ⟨_,_,duet_cell f g hj,duet_sample f g p q _ _⟩

lemma short_bill [MaskTheory] [WickTheory] (ha : Packet S .a a) (hb : Packet S .a b)
    (hj : 0 ≤ j) :
    ∀ᶠ ω in S.hp, Bill (S.s+j-1) (run .z (chord j (short N) a b) ω) := by
  obtain ⟨_,_,f,p⟩ := ha
  obtain ⟨_,_,g,q⟩ := hb
  have reg : Regular (bass j) (S.s+j-1) := Or.inr (by
    change _ ≠ (0:ℝ)
    linarith only [S.lower,hj])
  have h := (duet_sample f g p q j (short N)).wick_bill
    ((f.lane false).cook_two le_rfl (g.lane false) le_rfl zip_white
      (show Leg.Rich .right false false true from Bool.false_ne_true)
      (by norm_num) (bass_ticket j)) (by norm_num [bass]) reg slots2
  exact h.mono fun _ p => p.trans (by
    have p : (bass j).price (S.s+j-1+1.5) ≤ -1 := by
      simp only [bass,Rate.price,add_max,max_le_iff]
      constructor <;> linarith only [hj,S.upper]
    aprice [p])

variable {d e : ℝ} {q : Hy Line} {c : Grade}

lemma trim_ball {B : Budget} {r : Hy ℝ}
    (h : OBall B (vsob d) q r) : OBall B (vsob d) (trim q) r :=
  ((RBd.of_ball (.of_forall (bd_projOp ..))).ap h).trans (by fgrow [])

lemma wind_bill (h : Bill d q) (he : e+j ≤ d) : Bill e (rise j q) := by
  have g : Bd (vsob d) (vsob e) (rise (I:=Unit) j) 1 := by
    refine bd_diagOp zero_le_one (fun k => ?_)
    change height k ^ e * _ ≤ _ * height k ^ d
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (height_pos k).le _),
      ← Real.rpow_add (height_pos k),one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (height_min k) he
  exact ((RBd.of_ball (.of_forall g)).ap h).trans (by fgrow [])

lemma lower_bill (h : Bill d q) (he : e ≤ d) : Bill e q :=
  (wind_bill h (by simpa using he : e+0 ≤ d)).congr (.of_forall (rise_zero q))

section
variable [Later] [Harmony] [TorBoxAPI] {f : Stage ℝ}

lemma by_trim (h : Active f 1) (k : Bill S.s (trim (strip f))) : Paid S.s f := by
  have e : Bill 1 (strip f - trim (strip f)) := outside (h.map mono)
  exact ⟨h,of_strip h.smooth (((lower_bill e (by linarith only [S.upper] : S.s ≤ 1)).add k).congr
    (.of_forall (sub_add_cancel ..)))⟩
end

lemma Packet.scene [Harmony] {p : Frame c Unit} (h : Packet S c p) :
    ∀ᶠ ω in S.hp, Ev (strip (solo c p ω) = run c p ω) :=
  h.quick.mono fun _ g => strip_replay g

def echo [UIdx] (j : ℝ) (a b : Frame .a Unit) (ω : Toss) : Line :=
  tie (a ω) (fun i => rise (-j) (b ω i))

lemma chord_run [UIdx] [WickTheory] (j) (c : Hy Coat) (a b : Frame .a Unit) (ω : Toss) :
    run .z (chord j c a b) ω = dress c
      (join (run .a a ω) (rise (-j) (run .a b ω)) - echo j a b ω) := by
  have h : rise (-j) (run .a b ω) = wick1 ω.dice (fun i => rise (-j) (b ω i)) :=
    map_wickEval' ..
  have g := wick_mul11 join ω.dice (a ω) (fun i => rise (-j) (b ω i))
  rw [h, show run .a a ω = wick1 ω.dice (a ω) from rfl, g]
  erw [add_sub_cancel_right]
  exact (map_wickEval' ..).symm

lemma chord_split [UIdx] (j) (total miss : Line) :
    trim (rise (j-1) (dress (short N) total + miss)) =
      trim (rise (j-1) (total+miss) - dress (measureCoat j) total) := by
  classical
  funext k
  unfold trim
  rw [projOp_apply,projOp_apply]
  split
  · rename_i hk
    change height k ≤ N^2/2 at hk
    simp [rise_apply,dress_apply,measureCoat,shift,middle,topHat,hk]
    ring
  · rfl

lemma Blur.offset [MaskTheory] {y z : Shot ℝ} (h : Blur S y) (g : Dues S S.s (z-y)) :
    Blur S z := sub_add_cancel z y ▸ (Blur.paid g).add h

section
variable [MaskTheory] [WickTheory] [Harmony] [TorBoxAPI] [Later] {y : Shot ℝ}

lemma duet_phase (ha : Packet S .a a) (hb : Packet S .a b) (hj : 0 ≤ j)
    (h : ∀ᶠ ω in S.hp, Active (y ω) 1 ∧
      Ev (strip (y ω) = rise (j-1) (join (run .a a ω) (rise (-j) (run .a b ω)) - q)) ∧
      Bill (S.s+j-1) (echo j a b ω - q)) : Blur S y := by
  have p := duet_packet ha hb hj
  apply p.blur_z.offset
  filter_upwards [h,p.scene,p.loud,short_bill ha hb hj] with ω g e k r
  apply by_trim (g.1.sub k.active)
  refine (trim_ball (wind_bill (r.add g.2.2) (by linarith : S.s + (j-1) ≤ _))).congr ?_
  filter_upwards [e,g.2.1] with _ e l
  rw [map_sub,l,e,chord_run,chord_run,chord_split,sub_add_sub_cancel]

lemma Checkout.blur_out {τ : Stage ℝ} (h : Checkout S u v τ)
    (p : Packet S .a (voice u)) (q : Packet S .a (voice v)) :
    Blur S (glint (stem u * stem v - (fun _ => @τ))) := by
  refine duet_phase (q:=strip τ) p q (le_refl 0) ?_
  filter_upwards [p.loud,q.loud,p.scene,q.scene,h.heavy] with ω l k d e bill
  have t : Active (stem u ω * stem v ω) 1 := by simpa using (wide_mul l k).active
  have c := t.sub h.macro_fee.active
  refine ⟨c.lighter, ?_, ?_⟩
  · filter_upwards [d,e,strip_mul l.active.smooth k.active.smooth,strip_wind c.smooth (-1)]
      with _ d e f g
    rw [← d,← e,neg_zero,rise_zero,← f,← map_sub,zero_sub]
    exact g
  · exact (lower_bill bill (by linarith only [S.upper])).congr
      (.of_forall (by simp [echo,rise_zero]))

lemma Checkout.blur_in {τ : Stage ℝ} (h : Checkout S u v τ)
    (p : Packet S .a (voice u)) (q : Packet S .a (voice v)) :
    Blur S (stem u * glint (stem v)) := by
  have b : Lit S (glint (stem v)) 1 :=
    q.lit_glint.trans (by aprice [(lighting .a).2.1])
  refine duet_phase (q:=0) p q zero_le_one ?_
  filter_upwards [p.loud,q.loud,p.scene,q.scene,h.light,b] with ω l k d e bill g
  refine ⟨by simpa using (wide_mul l g).active, ?_, by simpa [echo]⟩
  filter_upwards [d,e,strip_mul l.active.smooth g.active.smooth,strip_wind k.active.smooth (-1)]
    with _ d e f w
  rw [sub_self,rise_zero,sub_zero,← d,← e,← w]
  exact f
end

/-! ## Syrup -/

/-- A deposit of size $N^{-d}$ at the user input (usually d=.94),
or a full-order deposit when the parameter is frozen (d=1). -/
def dropRate (d : ℝ) : Rate := ⟨1,1,0,-1.5-d⟩

variable {D : Family (Q → Line)}

abbrev flavor (S : Session) (F : Pad P NoiseSlot Unit) (D : Family (Q → Line)) :
    Pad (P × Q) NoiseSlot Unit :=
  cook Wire.rightUnit (syrup S.s N) (topHat N) F (fun q _ => D q)

lemma deposit [MaskTheory] [Testable Q] (S : Session)
    (hf : Cell .a F) (h : ∀ z : Family Q, OBall sharp 1 (D z) (N ^ (-d))) (i : Bool) :
    Ink sharp (mask i) (!i) (flavor S F D) (dropRate d) := by
  intro e
  have k : Cost sharp (mask true) true (fun q (_ : Unit) => D q) (N ^ (-d)) :=
    Open.of_output (fun z =>
      (h z).reindex (f:=fun x : Unit × Node => x.2)
        (.of_forall (by rintro _ ⟨_,_⟩ ⟨_,_⟩; simp)))
  have t := (hf.lane i).cook_cost le_rfl k (.of_forall (Wire.rightUnit_oriented ..))
    (show Leg.Rich .right _ _ (!i) from by cases i <;> simp [Leg.Rich]) (by norm_num)
    (syrup_ticket S e)
  refine (t.trans (by simp only [dropRate,Rate.price]; aprice [])).congr ?_
  exact (shift_cook e).mono (fun g => funext fun p => funext fun r => (g p r).symm)

abbrev Cup (q : Hy Line) :=
  Ev (TrueLine q) ∧ OBall sharp 1 q N⁻¹

abbrev Modest [UIdx] (x : Line) := TrueLine x ∧ Ball 1 x (N ^ (-0.94:ℝ))

open Classical in
def taste : Hy (Line → Line) := fun x => if Modest x then x else 0

lemma modest : Ev (∀ x, Modest (taste x)) := by
  filter_upwards [n_rate.1] with _ h x
  unfold taste
  split
  · assumption
  · exact ⟨map_zero _,Ball.zero.mono (by positivity)⟩

lemma Cup.taste_eq [Later] (h : Cup q) : Ev (taste q = q) := by
  obtain ⟨e,r,k,p⟩ := h
  have p' := p.mono sharp_le
  filter_upwards [e,k,(show Ev (r ≤ N ^ (-0.94:ℝ)) from by aprice [p',n_rate])] with _ e k g
  exact ite_eq_left (show Modest q from ⟨e,Ball.mono k g⟩)

/-- Low end of the user's deposit, roof cut included. -/
abbrev glean (S : Session) : Hy (FOp 3 Unit Unit) :=
  capIn N (syrup S.s N)

lemma flavor_eq [UIdx] (S : Session) (p : P × Q) (i : NoiseSlot) :
    flavor S F D p i = trim (join (trim (F p.1 i)) (glean S (D p.2))) := by
  simp [flavor,cook,Wire.rightUnit_run,mix_eq,capIn,dress_one,dress_hat,glean,trim]

set_option backward.isDefEq.respectTransparency false in
lemma glean_mirror [UIdx] (S : Session) : Mirror (glean S) :=
  fun _ h => dress_mirror (by intro; simp [syrup,height,brk_neg])
    _ (mirror_proj _ _ h)

lemma flavor_cell [MaskTheory] [Later] (S : Session) (hf : Cell .a F) :
    Cell .v1 (flavor S F taste) where
  real := by
    filter_upwards [hf.real,modest] with _ h k p i
    rw [flavor_eq]
    apply mirror_proj
    rw [join_real,mirror_proj _ _ (h ..),glean_mirror S _ (k _).1]
  supp := by
    refine .of_forall ?_
    intro _ p i
    rw [flavor_eq]
    exact supported_projOp _ _
  ink := by
    intro i x h
    change Bool at i
    change i ≠ x at h
    obtain rfl : x = !i := by cases x <;> cases i <;> simp_all only [Bool.not_false,Bool.not_true]
    exact ink_v1 ((deposit (D:=taste) (d:=0.94) S hf
      (fun z => RBall.of_ball (filter_all _ => ((¡modest) z).2)) i).mono sharp_le)

def vial (S : Session) (a : Frame .a Unit) (x : Strip Unit) : Frame .v1 Unit :=
  fun ω => fun i => trim (join (a ω i) (glean S (x ω)))

variable {x : Strip Unit}

lemma vial_packet [MaskTheory] [Later] (ha : Packet S .a a)
    (hx : ∀ᶠ ω in S.hp, Cup (x ω)) :
    Packet S .v1 (vial S a x) := by
  obtain ⟨_,_,f,p⟩ := ha
  refine ⟨_,_,flavor_cell S f,?_⟩
  filter_upwards [hx,p] with ω h k
  obtain ⟨v,e⟩ := k
  refine ⟨(v,x ω), ?_⟩
  filter_upwards [h.taste_eq,f.supp,e] with _ g s d
  funext i
  rw [flavor_eq]
  simp [vial,trim,← d,g,projOp_eq _ (s v i)]

lemma vial_thin [MaskTheory] (ha : Packet S .a a)
    (hx : ∀ᶠ ω in S.hp, Cup (x ω)) :
    Thin S (vial S a x) := by
  obtain ⟨_,_,f,p⟩ := ha
  filter_upwards [hx,p] with ω h k
  obtain ⟨v,e⟩ := k
  have n := deposit (D:=fun _ : Unit => x ω) (d:=1) S f (fun _ => h.2.trans (by aprice [])) false
  have t := hs_weight le_rfl n (.inl rfl) (d:=0) (v,())
  norm_num [Rate.price,dropRate,rise_zero] at t
  refine (t.trans (by aprice [])).congr ?_
  filter_upwards [f.supp,e] with _ s d
  funext j
  rw [flavor_eq]
  simp [Function.uncurry,vial,trim,← d,projOp_eq _ (s v j.1)]

lemma vial_run [UIdx] (a : Frame .a Unit) (x : Strip Unit) (ω) :
    run .v1 (vial S a x) ω = trim (join (run .a a ω) (glean S (x ω))) :=
  (map_wickEval' slots1 ω.dice (trim.comp (join.flip (glean S (x ω)))) (a ω)).symm

def pour (S : Session) (y : Shot ℝ) : Strip Unit :=
  fun ω => rise S.s (strip (y ω))

lemma high_bd (S : Session) :
    OBd sharp 1 (vsob 0) (rise (-1-S.s) - glean S) (N ^ (-0.9:ℝ)) := by
  classical
  let w : Hy Line := fun k => if height k ≤ N ^ (0.6:ℝ) then 0
    else ((height k ^ (-1-S.s) : ℝ) : ℂ)
  have p : Ev (diagOp w = rise (-1-S.s) - glean S) := by
    filter_upwards [show Ev (N ^ (0.6:ℝ) ≤ N^2/2) from by aprice []] with _ h
    apply LinearMap.ext; intro q
    funext k
    simp only [diagOp_apply,w,LinearMap.sub_apply,Pi.sub_apply,rise_apply,glean,capIn,
      LinearMap.comp_apply,dress_apply,projOp_apply,syrup]
    split
    · rename_i hk
      rw [ite_eq_left (show k ∈ roof N from hk.trans h)]
      simp
    · simp
  simp only [vsob_zero]
  refine (rBd_diagOp ?_).congr p
  intro k
  change 1 * ‖w k‖ ≲[sharp] N ^ (-0.9:ℝ) * 1
  have g : Ev (‖w k‖ = 0 ∨ (N ^ (0.6:ℝ) ≤ height k ∧
      ‖w k‖ = height k ^ (-1-S.s))) := by
    refine .of_forall ?_
    intro
    simp only [w]
    split
    · simp
    · exact .inr ⟨le_of_not_ge ‹_›, by
        rw [Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (height_pos _).le _)]⟩
  aprice [g,S.lower]

variable [TorBoxAPI] {y : Shot ℝ} {f : Stage ℝ}

lemma pour_cup (h : Dues S S.s y) : ∀ᶠ ω in S.hp, Cup (pour S y ω) := by
  filter_upwards [h] with _ k
  exact ⟨(k.active.smooth.map mono).vquick.flip.mono (fun e => shift_mirror _ _ e),
    ((RBd.of_ball (.of_forall (bd_rise _))).ap (sob_strip k.bill)).trans (by fgrow [])⟩

variable [Harmony] [Later]

lemma trimmed_zero (h : Active f 1)
    (k : OBall subpow (vsob 0) (trim (strip f)) (N ^ (-1.54:ℝ))) (S : Session) :
    Paid S.s f := by
  have t := ((spill_bd 0).mono sharp_le).ap
    (sob_strip (h.sob (by norm_num : (0:ℝ) ≤ 0+4)))
  exact by_zero h (of_strip h.smooth ((k.sub (t.trans (by aprice []))).congr
    (.of_forall (sub_sub_cancel ..)))) S

omit [TorBoxAPI] [Harmony] [Later] in
lemma trim_twice [UIdx] (x : Line) : trim (trim x) = trim x :=
  projOp_eq _ (supported_projOp _ _)

lemma pour_blur [WickTheory] [MaskTheory] (ha : Packet S .a a) (h : Dues S S.s y) :
    Blur S (solo .a a * glint y) := by
  have p := pour_cup h
  have v := vial_packet ha p
  apply (v.blur_v (vial_thin ha p)).offset
  filter_upwards [h,p,ha.loud,v.loud,ha.scene,ha.sound,v.scene] with ω g k l r d m e
  have w : Wide (lighter (y ω)) 1 := (dues_light g (by linarith only [S.lower])).trans
    (by aprice [])
  have b := (wide_mul l w).active.trans (show 1*1 ≲ₛ 1 from by fgrow [])
  apply trimmed_zero (b.sub r.active)
  have z := trim_ball ((cross_bd l.active.smooth l.bound).ap (((high_bd S).ap k.2).mono sharp_le))
  refine (z.trans (by aprice [])).congr ?_
  filter_upwards [strip_mul l.active.smooth w.active.smooth,strip_wind g.active.smooth (-1),
    d,m,e] with _ h t d m e
  have eq : strip (lighter (y ω)) = rise (-1-S.s) (pour S y ω) := by
    rw [pour,rise_rise,sub_add_cancel]
    exact t
  rw [map_sub,h,eq,e,vial_run,d,map_sub,trim_twice,← map_sub,
    ← map_sub, join_comm (m.2.finSupp (roof_finite _))]
  rfl

end

/-! ## Backing duet

Now A against any secondary voice; we need to show payment, modulo
a single type of Wick contraction (the heavy first noise).
-/

variable [Freq] {S : Session}

/-- Hit at the weak regularity index. -/
def Hit (S : Session) (p : Strip Unit) :=
  ∀ᶠ ω in S.hp, Bill (S.s-1) (p ω)

namespace Hit
variable {p q : Strip Unit}

lemma zero : Hit S 0 := .of_forall fun _ => RBall.zero
lemma add (h : Hit S p) (k : Hit S q) : Hit S (p+q) :=
  (h.and k).mono fun _ e => e.1.add e.2

lemma sum {I : Type} {f : I → Strip Unit} {s : Finset I} (h : ∀ i ∈ s, Hit S (f i)) :
    Hit S (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma eq (h : Hit S p) (e : ∀ ω [UIdx], p ω = (q ω : Line)) : Hit S q :=
  h.mono fun ω g => g.congr (.of_forall (e ω))
end Hit

variable {a : Frame .a Unit} {c : Grade} {b : Frame c Unit}

abbrev blend [UIdx] {L : Hy Type} (a : Frame .a Unit) (b : Roll L Unit) (ω : Toss) :=
  fun i j => join (a ω i) (b ω j)

def Pale : (c : Grade) → c.lbl Bool → Prop
  | .a => fun _ => False
  | .h3 => fun i => i.1 = false
  | _ => fun _ => True

omit [Freq] in
lemma Pale.white (h : c ≠ .a) : Pale c (white c) := by
  cases c <;> simp_all [Pale,white]

omit [Freq] in
lemma Pale.eligible {i : c.lbl Bool} (h : Pale c i) : Eligible (line c i true) := by
  cases c
  · exact h.elim
  all_goals simp only [Pale] at h
  all_goals simp [line,h]
  all_goals (try split) <;> constructor <;> norm_num

section
variable [MaskTheory] [WickTheory] [Later]
variable {O J : Hy Type} [∀ [UIdx], Fintype O] [∀ [UIdx], Fintype J] {n : ℕ}

lemma wire_hit (ha : Packet S .a a) (hb : Packet S c b)
    (W : Cable NoiseSlot (Label c) O J) (e : Holes O n)
    (i : c.lbl Bool) (need : c.Need i true) (pale : Pale c i)
    (orient : Ev (W.Oriented (mask false) (c.port i) (mask false) true true)) :
    Hit S (fun ω => wickEval e ω.dice (W.run (blend a b ω))) := by
  obtain ⟨_,F,f,l⟩ := ha
  obtain ⟨_,G,g,r⟩ := hb
  have p : Sample S (cook W 1 1 F G) (fun ω => W.run (blend a b ω)) := by
    filter_upwards [l,r] with ω h k
    obtain ⟨x,h⟩ := h
    obtain ⟨y,k⟩ := k
    refine ⟨(x,y), ?_⟩
    filter_upwards [h,k,f.supp,g.supp] with _ h k s t
    refine congrArg W.run (funext fun i => funext fun j => ?_)
    unfold blend
    rw [mix_roof _ _ (s _ _) (t _ _),dress_one,dress_one,← h,← k]
  have t := ((f.lane false).mono sharp_le).cook_two le_rfl
    ((g.ink need).mono (budget_le c)) pale.eligible.ok orient
    (show Leg.Rich .right false false true from Bool.false_ne_true)
    (by norm_num) (cross_ticket pale.eligible)
  have reg : Regular crossfade (S.s-1) := Or.inr (by
    change _ ≠ (0:ℝ)
    linarith only [S.lower])
  exact (p.wick_bill t (by norm_num [crossfade]) reg e).mono fun _ h =>
    save h (by
      have p : crossfade.price (S.s-1+1.5) < -1 := by
        simp only [crossfade,Rate.price,add_max,max_lt_iff]
        constructor <;> linarith only [S.upper]
      aprice [p])

lemma zip_hit (ha : Packet S .a a) (hb : Packet S c b) (h : c ≠ .a)
    (e : Holes (NoiseSlot × Label c) n) :
    Hit S (fun ω => wickEval e ω.dice (Wire.zip.run (blend a b ω))) :=
  wire_hit ha hb Wire.zip e (white c) (white_need c) (Pale.white h) (by
    simp only [white_port]
    exact zip_white)

end

/-- Sharp insertion against V1. Freeze the right to use the stronger
actual HS estimate. -/
lemma bus_hit [MaskTheory] {b : Frame .v1 Unit}
    (ha : Packet S .a a) (hb : Packet S .v1 b) (t : Thin S b) :
    Hit S (fun ω => tie (a ω) (b ω)) := by
  obtain ⟨_,_,f,p⟩ := ha
  filter_upwards [p,hb.shape,t] with ω e g h
  obtain ⟨v,e⟩ := e
  have k : Cost sharp (mask true) true (fun _ : Unit => b ω) N⁻¹ :=
    (MaskOBd.of_ball h).const
  have s := ((f.lane false).cook_cost le_rfl k
    (.of_forall (Wire.pair_oriented false (mask true) true true (by simp)))
    (show Leg.Rich .left false false true from Bool.false_ne_true) (by norm_num)
    bus_ticket).ball (v,()) ()
  simp only [one_mul] at s
  apply lower_bill _ (by linarith only [S.upper] : S.s-1 ≤ 0)
  simp only [Bill,vsob_zero]
  refine s.congr ?_
  filter_upwards [e,g,f.supp] with _ e g d
  change _ = Wire.pair.run (blend a b ω) ()
  refine congrArg (fun t => Wire.pair.run t ()) (funext fun i => funext fun j => ?_)
  rw [mix_roof _ _ (d _ _) (g j).2,dress_one,dress_one]
  rw [blend,← e]

/-! The Wick expansions. -/

def verse (a : Frame .a Unit) (c : Grade) (b : Frame c Unit) : Strip Unit :=
  fun ω => join (run .a a ω) (run c b ω)

abbrev leave₁ (a : Frame .a Unit) (b : Frame .h1 Unit) : Strip Unit :=
  fun ω => tie (a ω) (b ω)

abbrev leave₃ (a : Frame .a Unit) (b : Frame .h3 Unit) : Strip Unit :=
  fun ω => wick2 ω.dice (cross13₂head (blend a b ω))

variable [MaskTheory] [WickTheory] [Later]

lemma hit_h1 {b : Frame .h1 Unit} (ha : Packet S .a a) (hb : Packet S .h1 b) :
    Hit S (verse a .h1 b - leave₁ a b) := by
  refine (zip_hit ha hb (by decide) slots2).eq ?_
  intro ω _
  have e := wick_mul11 join ω.dice (a ω) (b ω)
  rw [cross11₂_eq] at e
  exact eq_sub_of_add_eq e.symm

lemma hit_v1 {b : Frame .v1 Unit} (ha : Packet S .a a) (hb : Packet S .v1 b)
    (k : Thin S b) :
    Hit S (verse a .v1 b) := by
  refine ((zip_hit ha hb (by decide) slots2).add (bus_hit ha hb k)).eq ?_
  intro ω _
  have e := wick_mul11 join ω.dice (a ω) (b ω)
  rw [cross11₂_eq] at e
  exact e.symm

lemma hit_z {b : Frame .z Unit} (ha : Packet S .a a) (hb : Packet S .z b) :
    Hit S (verse a .z b) := by
  have r := fun t => wire_hit ha hb (wire12₁ t) slots1
    (wire12₁bit t true, !(wire12₁bit t true))
    (by cases t <;> simp [Grade.Need,wire12₁bit]) trivial
    (.of_forall (wire12₁_oriented t true))
  refine ((zip_hit ha hb (by decide) slots3).add ((r true).add (r false))).eq ?_
  intro ω _
  have e := wick_mul12 join ω.dice (a ω) (b ω)
  rw [cross12₃_eq,cross12₁_eq,Fintype.sum_bool,map_add] at e
  exact e.symm

lemma hit_h3 {b : Frame .h3 Unit} (ha : Packet S .a a) (hb : Packet S .h3 b) :
    Hit S (verse a .h3 b - leave₃ a b) := by
  have r := fun t => wire_hit ha hb (wire13₂rest t) slots2 (false,t,!t)
    (by simp [Grade.Need]) rfl (.of_forall (wire13₂rest_oriented t))
  have p := (zip_hit ha hb (by decide) slots4).add ((r true).add (r false))
  refine p.eq ?_
  intro ω _
  have e := wick_mul13 join ω.dice (a ω) (b ω)
  rw [cross13₄_eq,cross13₂rest_eq,Fintype.sum_bool,map_add] at e
  exact eq_sub_of_add_eq e.symm

lemma hit_v3 {b : Frame .v3 Unit} (ha : Packet S .a a) (hb : Packet S .v3 b) :
    Hit S (verse a .v3 b) := by
  have r := fun t => wire_hit ha hb (wire13₂rest t) slots2 (false,t,!t)
    (by simp [Grade.Need]) trivial (.of_forall (wire13₂rest_oriented t))
  have p := (zip_hit ha hb (by decide) slots4).add ((r true).add (r false))
  refine (p.add (wire_hit ha hb wire13₂head slots2 (true,false,false)
    (by simp [Grade.Need]) trivial (.of_forall wire13₂head_oriented))).eq ?_
  intro ω _
  have e := wick_mul13 join ω.dice (a ω) (b ω)
  rw [cross13₄_eq,cross13₂rest_eq,Fintype.sum_bool,map_add] at e
  exact e.symm

variable [TorBoxAPI] [Harmony]

lemma see_verse (ha : Packet S .a a) (hb : Packet S c b) :
    ∀ᶠ ω in S.hp, Ev (strip (solo .a a ω * solo c b ω) = verse a c b ω) := by
  filter_upwards [ha.loud,hb.loud,ha.scene,hb.scene] with _ l k d e
  filter_upwards [d,e,strip_mul l.active.smooth k.active.smooth] with _ d e h
  rw [h,d,e,verse]

lemma hit_w (h : weakGrade c) (ha : Packet S .a a) (hb : Packet S c b) :
    Hit S (verse a c b) := by
  have g := Lit.cheap (Lit.mul ha.loud hb.solo_lit) (by aprice [weak_amp h])
  filter_upwards [g,see_verse ha hb] with _ p e
  exact (sob_strip p.bill).congr e

variable {u v : Stock Unit}

def reserve (a : Frame .a Unit) (v : Stock Unit) (c : Grade) : Strip Unit :=
  (if c = .h1 then leave₁ a (slot v .h1) else 0) +
    (if c = .h3 then leave₃ a (slot v .h3) else 0)

lemma hit (h : c ≠ .a) (ha : Packet S .a a) (g : Pack S v) :
    Hit S (verse a c (slot v c) - reserve a v c) := by
  have k : Packet S c (slot v c) := g.packet c
  cases c
  · contradiction
  case h1 => simpa [reserve] using hit_h1 ha k
  case z => simpa [reserve] using hit_z ha k
  case h3 => simpa [reserve] using hit_h3 ha k
  case v1 => simpa [reserve] using hit_v1 ha k g.thin
  case v3 => simpa [reserve] using hit_v3 ha k
  all_goals simpa [reserve] using hit_w (by simp [weakGrade]) ha k

omit [MaskTheory] [WickTheory] [Later] [TorBoxAPI] [Harmony] in
lemma reserve_sum (a : Frame .a Unit) (v : Stock Unit) :
    ∑ c ∈ second, reserve a v c = (fun ω [UIdx] => tie (a ω) (humOne v ω)) := by
  simp [reserve,Finset.sum_add_distrib,second]
  funext ω idx
  change tie _ _ + wick2 ω.dice (cross13₂head (blend a (slot v .h3) ω)) = tie _ _
  let z := fun i j => join (a ω i) (v ω .h3 (i,j))
  have e : cross13₂head (blend a (slot v .h3) ω) = ∑ i, z i :=
    funext fun j => by rw [Finset.sum_apply]; rfl
  rw [e,map_sum,tie,tie,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold humOne hSingle
  rw [map_add]
  exact congrArg (_ + ·) (map_wickEval' ..).symm

lemma crown_hit (g : Pack S u) (k : Pack S v) :
    Hit S (fun ω => strip (stem u ω * crown v ω) - tie (voice u ω) (humOne v ω)) := by
  have f : Packet S .a (voice u) := g.packet .a
  have h := Hit.sum (s:=second) (fun c hc => hit (Finset.mem_erase.mp hc).1 f k)
  rw [Finset.sum_sub_distrib,reserve_sum] at h
  have see : ∀ᶠ ω in S.hp, ∀ c, Ev (strip (stem u ω * part v c ω) =
      verse (voice u) c (slot v c) ω) :=
    eventually_all.mpr (fun c => see_verse f (k.packet c))
  filter_upwards [h,see] with _ p s
  refine p.congr ?_
  filter_upwards [eventually_all.mpr s] with _ e
  simp only [Pi.sub_apply,map_sum,crown,Finset.sum_apply,Finset.mul_sum,e]

variable {τ : Stage ℝ} {y z : Shot ℝ}

lemma lit_back (g : Pack S u) (k : Pack S v) :
    Lit S (stem u * crown v) 1 :=
  Lit.trans (Lit.mul (g.packet .a).loud k.lower) (by aprice [])

namespace Checkout

lemma dues (h : Checkout S u v τ) (g : Cast S u y) (k : Cast S v z) :
    Dues S (S.s-1) (y*z - stem u * stem v) := by
  have t := g.beat k
  rw [← sub_add_cancel (y*z - stem u * stem v) (stem u * crown v + stem v * crown u)]
  refine t.add ?_
  filter_upwards [crown_hit g.toPack k.toPack,crown_hit k.toPack g.toPack,
    h.insert, Lit.add (lit_back g.toPack k.toPack) (lit_back k.toPack g.toPack)]
    with ω l r p w
  refine ⟨w.active,of_strip w.active.smooth ?_⟩
  refine ((l.add r).add (lower_bill p (by linarith only [S.upper]))).congr ?_
  exact .of_forall (by
    intro
    rw [sub_add_sub_comm,sub_add_cancel,← map_add]; rfl)

lemma out_light (h : Checkout S u v τ) (g : Cast S u y) (k : Cast S v z) :
    Blur S (glint (y*z - (fun _ => @τ))) := by
  refine (h.blur_out (g.packet _) (k.packet _)).offset ?_
  rw [← map_sub,sub_sub_sub_cancel_right]
  filter_upwards [h.dues g k] with _ p
  exact p.lighter.lower (by linarith)

lemma in_light (h : Checkout S u v τ) (g : Cast S u y) (k : Cast S v z) :
    Blur S (y * glint z) :=
  ((h.blur_in (g.packet _) (k.packet _)).add (pour_blur (g.packet _) k.dues)).offset
    (by rw [← sub_sub]; exact g.gleam k)
end Checkout

lemma Cast.product (h : Cast S u y) (g : Blur S z) :
    Dues S (S.s-1) (y*z) := by
  obtain ⟨v,e,k⟩ := g
  have p : Dues S (S.s-1) (y*z - stem u * stem v) :=
    (quiet_checkout e S u).dues h k
  have f : stem v = 0 :=
    (congrArg down (e.silent .a (by decide) (by decide))).trans (map_zero _)
  simpa [f] using p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Signals
