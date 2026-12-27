module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Singer


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Subobject
open P2 Sound Shore Depth Log Wide Common
open Local SharedCat Adic FM Mobile

section caps

variable {R : Realization} {p : Nat.Primes} {X : Shore R}
  (Q : X.QPilot) {s t : ℝ} (k : s ≤ t) (m : X.Mobile p)
  {β : ℝ} {a : Caps}

private lemma supp (p : Nat.Primes) (a : Caps) :
    ∃ S : Finset Nat.Primes, p ∈ S ∧ Supported (Splaces ℚ S) a := by
  classical
  let f : Place ℚ → Nat.Primes := fun
    | .finite q => q
    | .infinite _ => p
  refine ⟨insert p (a.support.image f), Finset.mem_insert_self .., fun v hv => ?_⟩
  cases v with
  | finite q =>
    rw [← Finsupp.notMem_support_iff]
    exact fun h => hv ((finite_mem_Splaces _).mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f h)))
  | infinite w => exact (hv (infinite_mem_Splaces ..)).elim

private lemma cap_low {l r : ℝ} (le : l ≤ r) (ok : a (.finite p) = -β) :
    ((m.slot β).U l 0).pull (X.flarp p p r a) ≤
      imageSubobject ((surfaced R p).map (X.raise le (.refl a))) := by
  rw [m.slot_base,show X.beach p p l β = X.beach p p l (-a (.finite p)) by rw [ok,neg_neg]]
  let T := (X.beach p p l (-a (.finite p))).pull (X.flarp p p r a)
  obtain ⟨S,hp,ha⟩ := supp p a
  have d := m.buoyant.beach_displays hp l ha
  have g (q : S) : (X.beach p q l (-a (.finite q))).Factors
      ((T.arrow ≫ X.cable p r ha) ≫ limMap (X.loc p (Splaces ℚ S) (.finite q))) := by
    rw [assoc, cable_loc]
    rcases q with ⟨q,hq⟩
    by_cases ne : q = p
    · subst q
      exact (MapsTo.pull (X.flarp p p r a) (X.beach p p l (-a (.finite p)))).factors
    · change (X.beach p q _ _).Factors _
      rw [m.buoyant.beach_still _ ne l r]
      exact factors_of_factors_right _ (X.flare_depth ..)
  obtain ⟨z,hz⟩ := (d.range _).mpr g
  have foot : d.foot = X.cable p l ha := (cancel_mono _).mp
    (d.foot_α.trans (X.cable_arch p ha).symm)
  rw [foot] at hz
  have comp : (surfaced R p).map (X.raise le (.refl a)) ≫ X.cable p r ha =
      X.cable p l ha := by
    simpa only [Functor.map_comp] using! congrArg lim.map
      (X.raise_dive p S ha le (.refl a) ha)
  have zT : z ≫ (surfaced R p).map (X.raise le (.refl a)) = T.arrow := by
    rw [← cancel_mono (X.cable p r ha), assoc, comp, hz]
  change T ≤ _
  conv_lhs => rw [show T = imageSubobject T.arrow by rw [imageSubobject_mono,mk_arrow],
    ← zT,image_comp]
  exact push_le_image ..

private lemma chord_step (r : ℝ) (ok : a (.finite p) = -β)
    (le : Below (pdepth p β) a) :
    m.chord r ok.le ≫ (singer Q k m β).app r = ascend p Q k r a := by
  let l := min s r
  have lr := min_le_right s r
  let P := soloPatch m β
  let f := (surfaced R p).map (X.raise (le_refl r) le)
  have loc : P.loc r = f ≫ m.chord r ok.le := by
    rw [islet_chord]
    simpa only [ofLE_refl,comp_id] using! m.chord_raise (le_refl r) le (le_refl _) _ ok.le
  apply ap_ext
  intro z
  obtain ⟨x,y,e⟩ := Ripple.span P r l lr (ap (m.chord r ok.le) z)
  have low : z - ap f x ∈ ((m.slot β).U l 0).pull (X.flarp p p r a) := by
    rw [loc,ap_comp] at e
    erw [mem_pull, ← m.chord_arrow r ok.le, ap_comp, map_sub (ap _), ← e,
      add_sub_cancel_left, ap_ofLE]
    exact ⟨y,rfl⟩
  obtain ⟨w,hw⟩ := (mem_imageSubobject ..).mp
    ((FM.le_iff.mp (cap_low m lr ok)) low)
  rw [ap_comp, ← e, map_add, ← ap_comp,singer_loc, ← ap_comp,
    Ripple.natural _ lr, singer_zero _ _ _ _ (min_le_left s r),
    sub_eq_iff_eq_add.mp hw.symm,map_add, ← ap_comp, ← ap_comp]
  rw [ascend_raise,ascend_raise,ascend_zero _ _ _ (min_le_left s r)]
  simp
  rfl

lemma chord_singer (r : ℝ) (ok : a (.finite p) ≤ -β) :
    m.chord r ok ≫ (singer Q k m β).app r = ascend p Q k r a := by
  let b := a ⊔ pdepth p β
  have ob : b (.finite p) = -β := by simpa [b] using ok
  have h := m.chord_raise (le_refl r) (.of_le le_sup_left) (le_refl _) ok ob.le
  rw [ofLE_refl,comp_id] at h
  rw [h,assoc,chord_step Q k m r ob (.of_le le_sup_right), ascend_raise]

lemma lash_step (r : ℝ) (ok : a (.finite p) ≤ -β) :
    (coral p (X.Γ r a)).Lash (ice p X s t) (Q.chart.board k r a)
      (m.chord r ok ≫ (singer Q k m β).app r) := by
  rw [chord_singer]
  exact lash_ascend ..

end caps

section propagation
open Preadditive
variable {C : Type*} [Category* C] [Abelian C] {H D : C} {p : Nat.Primes}

/-- On a step, x is injective on readings into a torsion-free target.
(Use the binomial with nonzero constant.) -/
private lemma step_cancel (tf : TF p D) (x : ℕ → (H ⟶ H))
    (plus : ∀ i j, x (i+j) = x i ≫ x j) (zero : x 0 = 𝟙 _)
    (n : ℕ) (hn : 0 < n) (b : ℕ) {f : H ⟶ D}
    (hf : iter (x n - (p : ℕ) • 𝟙 _) b ≫ f = 0)
    (k : ℕ) (h : x k ≫ f = 0) : f = 0 := by
  induction b generalizing f with
  | zero => simpa using hf
  | succ b ih =>
    rw [iter_succ,assoc] at hf
    have i := ih hf (by
      rw [sub_comp, nsmul_comp,id_comp, comp_sub,comp_nsmul,h,
        ← assoc, ← plus,Nat.add_comm,plus,assoc,h]
      simp)
    rw [sub_comp,nsmul_comp,id_comp,sub_eq_zero] at i
    suffices ∀ l m : ℕ, k ≤ l+m → x l ≫ f = 0 by simpa [zero] using this 0 k (by simp)
    intro l m a
    induction m generalizing l with
    | zero =>
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ l by simpa using a)
      rw [plus,assoc,h,comp_zero]
    | succ m ih =>
      apply tf.cancel
      rw [← comp_nsmul, ← i, ← assoc, ← plus, smul_zero]
      exact ih _ (by omega)

variable [HasLimitsOfShape ℕᵒᵖ C] {A : Slot p H}

private lemma ripple_cancel (tf : TF p D) (y : Ripple A D)
    (zero : y.app 0 = 0)
    (hk : ∀ r, ∃ k, ux A r 0 k ≫ y.app r = 0)
    (r : ℝ) : y.app r = 0 := by
  obtain ⟨m,hm⟩ := grid_cofinal p r
  rw [← y.natural hm]
  suffices ∀ n, y.app (grid p n) = 0 by rw [this m, comp_zero]
  intro n
  induction n with
  | zero => rw [grid_zero]; exact zero
  | succ n ih =>
    let e := p.val^(n+1)
    obtain ⟨k,hk'⟩ := hk (grid p (n+1))
    refine step_cancel tf _ (ux_add _ _ _) (ux_zero ..) e (pow_pos p.prop.pos _) A.height ?_ k hk'
    have w := (grid_strictMono p).monotone (Nat.le_succ n)
    let B := A.U (grid p (n+1)) 0
    have sq : (ux A (grid p (n+1)) 0 e - p.val • 𝟙 _) ≫ B.arrow =
        B.arrow ≫ (A.x e - p.val • 𝟙 _) := by simp [B]
    have fac : iter (ux A (grid p (n+1)) 0 e - p.val • 𝟙 _) A.height =
        (A.step n 0).restrict ≫ ofLE _ _ (A.mono w 0) := by
      rw [← cancel_mono B.arrow, iter_sq sq, assoc,
        show B.arrow = (A.U _ _).arrow from rfl, ofLE_arrow, MapsTo.restrict_arrow]
    rw [fac,assoc,y.natural w,ih,comp_zero]

end propagation

variable {R : Realization} {p : Nat.Primes} {X : Shore R}
  {Q : X.QPilot} {s t : ℝ} {m : X.Mobile p} {b g : ℕ}

lemma Resonant.every (h : Resonant Q m g) (k : s ≤ t)
    (lo : 0 ≤ s) (hi : t ≤ grid p b) (β : ℝ) :
    (singer Q k m β).Kills b g := by
  rcases le_total 0 β with l | l
  · exact h.at_depth k lo hi l
  let A := m.slot β
  let C := m.slot 0
  let u := singer Q k m β
  let y : Ripple A (globe p X s t) := {
    app r := fugue p (ux A r 0) b g ≫ u.app r
    natural {r r'} lr := by
      rw [← u.natural lr,
        fugue_natural_assoc p _ (y:=ux A r' 0) _]
      intro i
      rw [← cancel_mono (A.U r' 0).arrow]
      simp [A]
  }
  refine fun r => ripple_cancel ((keel R p).tf _) y ?_ ?_ r
  · change _ ≫ (singer Q k m β).app 0 = _
    rw [singer_zero _ _ _ _ lo,comp_zero]
  intro r
  obtain ⟨n,he⟩ := Splice.depth_tail p β 0
  let j := n * p.val
  have dj : (j : ℝ) / p.val = n := by
    rw [div_eq_iff (by exact_mod_cast p.prop.pos.ne')]
    exact_mod_cast (rfl : j = _)
  have lands : MapsTo (A.x j) (A.U r 0) (C.U r 0) := by
    refine (A.push_x_le ..).trans ?_
    rw [zero_add,dj,m.slot_base]
    exact X.beach_anti _ _ _ he
  let ι := ofLE (C.U r 0) (A.U r 0) (m.anti l r 0)
  have eq : ux A r 0 j = lands.restrict ≫ ι := by
    rw [← cancel_mono (A.U r 0).arrow]
    simp [ι]
  have vanish : ι ≫ y.app r = 0 := by
    change ι ≫ fugue p (ux A r 0) b g ≫ u.app r = 0
    rw [← fugue_natural_assoc p _ (x:=ux C r 0) _,
      singer_anti Q k m l]
    · exact h k lo hi r
    · intro i
      rw [← cancel_mono (A.U r 0).arrow]
      simp [ι]
      rfl
  exact ⟨j, by rw [eq,assoc,vanish,comp_zero]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
