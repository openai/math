module

public import OAI.NumberTheory.BSD.C04.Slot.Gain
import OAI.NumberTheory.BSD.C03.Form.Maps

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace SlotProof
open Filter Topology

variable {A : AC} {pr : Set Nat.Primes}

private theorem affine (f : ℝ → ℝ) (hf : Monotone f)
    (hs : ∀ a b c d : ℝ, a ≤ b → c ≤ d → a ≤ c → b ≤ d → b - a = d - c →
      f b - f a = f d - f c) (a b : ℝ) :
    f b - f a = (b - a) * (f 1 - f 0) := by
  have pos (x y : ℝ) (hy : 0 ≤ y) : f (x + y) - f x = f y - f 0 := by
    rcases le_total x 0 with h|h
    · apply hs <;> linarith
    · symm; apply hs <;> linarith
  let F : ℝ →+ ℝ :=
    { toFun := fun x => f x - f 0
      map_zero' := sub_self _
      map_add' := by
        intro x y
        rcases le_total 0 y with h|h
        · linarith [pos x y h]
        · have e := pos (x+y) (-y) (by linarith)
          have e' := pos y (-y) (by linarith)
          rw [add_neg_cancel_right] at e
          rw [add_neg_cancel] at e'
          linarith }
  have up (x : ℝ) : F x ≤ x * F 1 := by
    by_contra! h
    have h' : ∀ᶠ t : ℝ in 𝓝 x, t * F 1 < F x :=
      (tendsto_id.mul_const _).eventually (gt_mem_nhds h)
    obtain ⟨l,r,⟨hl,hr⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp h'
    obtain ⟨q,hq,hqr⟩ := exists_rat_btwn hr
    have h'' : F q = q * F 1 := by simpa [Rat.smul_def] using map_rat_smul F q 1
    have e : F x ≤ F q := sub_le_sub_right (hf hq.le) _
    exact (e.trans_eq h'').not_gt (he ⟨hl.trans hq,hqr⟩)
  have eq (x : ℝ) : F x = x * F 1 := by
    refine (up x).antisymm ?_
    simpa using up (-x)
  have e := eq (b-a)
  rw [map_sub] at e
  simpa [F] using e

section
variable {B D B' D' : A.Bundle} {v : A.BarePlace}

theorem map_sp_eq (i : B ⟶ᵦ B') (hi : Injective i.fiber) (t : ℝ)
    (hit : Injective (i.red v t)) {U : B.Cut} (hu : B.Good U) :
    (i.red v t).map (v.sp t B U) = v.sp t B' (i.fiber.map U) := by
  apply A.eq_of_dlen _ (by rw [v.len_R, v.len_R])
  · rw [A.dlen_map_of_injective hit, v.dlen_sp _ (hu.map i),
      v.dlen_sp _ hu, Hom.len_map_of_injective hi]
  · rw [v.sp_eq, v.sp_eq, ← Hom.comp_map]
    exact (v.proj t B'.obj).map_mono (i.map_sat_le hu) |>.trans' (by rw [← Hom.comp_map]; exact le_rfl)

theorem gain_sq {f : B ⟶ᵦ D} {g : B' ⟶ᵦ D'} (hf : f.Sharp v) (hg : g.Sharp v)
    {i : B ⟶ᵦ B'} {j : D ⟶ᵦ D'} (sq : j ∘ᵦ f = g ∘ᵦ i)
    (hi : Injective i.fiber) (hir : ∀ t, Injective (i.red v t))
    (hjr : ∀ t, Injective (j.red v t))
    {U : B.Cut} (hu : B.Good U) :
    f.gain U = g.gain (i.fiber.map U) := by
  apply tendsto_nhds_unique (tendsto_gain hf hu)
  refine (tendsto_gain hg (hu.map i)).congr (fun t => ?_)
  rw [ker_sq (Bundle.Hom.red_sq v t sq) (hjr t),
    ← map_sp_eq i hi t (hir t) hu, ← Hom.map_inf_comap,
    A.dlen_map_of_injective (hir t)]

end

variable [A.Tensor] {V : PlaceEnv A pr}
  {T : RadDiag A pr} (ht : T.IsSharp V)
include ht

theorem good_iff
    {p : pr} {U : ∀ w, (T.obj w).Cut} (hp : T.Follows p U) (a b : ℝ) :
    (T.obj a).Good (U a) ↔ (T.obj b).Good (U b) := by
  have step {a b : ℝ} (h : a ≤ b) :
      (T.obj a).Good (U a) ↔ (T.obj b).Good (U b) := by
    rw [← hp h]
    constructor
    · exact fun ha => ha.map _
    · intro hb
      rw [← Hom.comap_map_of_injective (ht.sharp p h).bijective.injective (U a)]
      exact hb.comap _
  rcases le_total a b with h|h
  · exact step h
  · exact (step h).symm

theorem len_eq
    {p : pr} {U : ∀ w, (T.obj w).Cut} (hp : T.Follows p U) (a b : ℝ) :
    len (U a) = len (U b) := by
  have step {a b : ℝ} (h : a ≤ b) : len (U a) = len (U b) := by
    rw [← hp h, Hom.len_map_of_injective (ht.sharp p h).bijective.injective]
  rcases le_total a b with h|h
  · exact step h
  · exact (step h).symm

theorem price_affine
    {p q : pr} (hpq : p ≠ q) {U : ∀ w, (T.obj w).Cut}
    (hu : ∀ w, (T.obj w).Good (U w))
    (hp : T.Follows p U) (hq : T.Follows q U)
    (a b : ℝ) :
    (T.obj b).price (U b) - (T.obj a).price (U a) = (b - a) * T.rate U := by
  apply affine (fun w => (T.obj w).price (U w))
  · intro a b h
    dsimp
    rw [← hp h]
    exact (T.rad p h).price_le_map_of_injective (ht.sharp p h).bijective.injective _
  · intro a b c d hab hcd hac hbd he
    have e := gain_sq (ht.sharp p hab) (ht.sharp p hcd)
      (ht.rad_comm p q hab hbd _ hcd he) (ht.sharp q hac).bijective.injective
      (fun t => (red_other (ht.sharp _ _) (V.coprime hpq.symm) t).injective)
      (fun t => (red_other (ht.sharp _ _) (V.coprime hpq.symm) t).injective) (hu a)
    rwa [hq hac, Bundle.Hom.gain, Bundle.Hom.gain, hp hab, hp hcd] at e

theorem mass_affine
    (a b : ℝ) :
    (T.obj b).mass - (T.obj a).mass =
      (b - a) * ((T.obj 1).mass - (T.obj 0).mass) := by
  obtain ⟨p⟩ := V.exists_prime
  obtain ⟨q,h⟩ := V.exists_ne p
  have H (p : pr) : T.Follows p (fun _ => ⊤) := by
    intro a b h
    rw [Hom.map_top, Hom.range_eq_top.mpr (ht.sharp p h).bijective.surjective]
  simpa [BDiag.rate] using price_affine ht h (fun w => (T.obj w).good_top) (H _) (H _) a b

omit ht in
/-- Extend a section from a tail. `R` means compatibility along an edge;
`q` is a direction allowing backwards lift. -/
theorem diamond_extend {P : Type*} (X : ℝ → Sort*)
    (R : P → ∀ {a b}, a ≤ b → X a → X b → Prop)
    (q : P)
    (lift : ∀ {a b} (h : a ≤ b) (y : X b), ∃ x, R q h x y)
    (sq : ∀ (p : P) {a b c d} (hab : a ≤ b) (hbd : b ≤ d) (hac : a ≤ c) (hcd : c ≤ d),
      b - a = d - c → ∀ {x y z w},
        R q hac x z → R p hcd z w → R q hbd y w → R p hab x y)
    (l : ℝ) (f : ∀ a, l ≤ a → X a)
    (hf : ∀ p a b ha hb (h : a ≤ b), R p h (f a ha) (f b hb)) :
    ∃ g : ∀ a, X a, (∀ p a b (h : a ≤ b), R p h (g a) (g b)) ∧
      ∀ a h, g a = f a h := by
  have choose_x (a : ℝ) :
      ∃ x : X a,
        R q (le_max_right l a) x (f _ (le_max_left l a)) ∧ ∀ h, x = f a h := by
    by_cases h : l ≤ a
    · exact ⟨f a h,hf ..,fun _ => rfl⟩
    · obtain ⟨x,r⟩ := lift (le_max_right l a) (f _ (le_max_left l a))
      exact ⟨x,r,fun hh => (h hh).elim⟩
  choose g hg hg' using choose_x
  have tail {p : P} {a b} (h : a ≤ b) (hb : l ≤ b) :
      R p h (g a) (f b hb) := by
    let d := max l a + (b - a)
    have hcd : max l a ≤ d := le_add_of_nonneg_right (by linarith)
    have hbd : b ≤ d := by dsimp [d]; linarith [le_max_right l a]
    exact sq p h hbd (le_max_right l a) hcd (by dsimp [d]; linarith)
      (hg a) (hf _ _ _ _ (hb.trans hbd) _) (hf ..)
  refine ⟨g,fun p a b h => ?_,hg'⟩
  let d := max l a + (b - a)
  have hcd : max l a ≤ d := le_add_of_nonneg_right (by linarith)
  have hbd : b ≤ d := by dsimp [d]; linarith [le_max_right l a]
  exact sq p h hbd (le_max_right l a) hcd (by dsimp [d]; linarith)
    (hg a) (hf _ _ _ _ ((le_max_left _ _).trans hcd) _) (tail hbd _)

omit ht in
def EdgeLaw {P : Type*} {C : Stage} (S : ℝ → C.Obj)
    (s : P → ∀ {a b}, a ≤ b → S a ⟶ₒ S b) :=
  ∀ (p q : P) {a b c d} (hab : a ≤ b) (hbd : b ≤ d) (hac : a ≤ c) (hcd : c ≤ d),
    b - a = d - c →
      (s q hbd).comp (s p hab) = (s p hcd).comp (s q hac)

omit ht in
theorem extend_arrow {P : Type*} {C : Stage} {S U : ℝ → C.Obj}
    {s : P → ∀ {a b}, a ≤ b → S a ⟶ₒ S b} {u : P → ∀ {a b}, a ≤ b → U a ⟶ₒ U b}
    (hs : EdgeLaw S s) (hu : EdgeLaw U u) (q : P)
    (hq : ∀ {a b} (h : a ≤ b), Bijective (u q h))
    (c : ℝ) (f : ∀ w, c ≤ w → S w ⟶ₒ U w)
    (hf : ∀ p a b ha hb (h : a ≤ b),
      (f b hb).comp (s p h) = (u p h).comp (f a ha)) :
    ∃ g : ∀ w, S w ⟶ₒ U w,
      (∀ p a b (h : a ≤ b), (g b).comp (s p h) = (u p h).comp (g a)) ∧
      ∀ w h, g w = f w h := by
  refine diamond_extend (fun w => S w ⟶ₒ U w)
    (fun p _ _ h x y => y.comp (s p h) = (u p h).comp x) q ?_ ?_ c f hf
  · intro a b h y
    let e : U a ≅ₒ U b := ⟨_,hq h⟩
    exact ⟨e.symm.hom.comp (y.comp (s q h)),
      Hom.ext fun z => (e.apply_symm_apply ((y.comp (s q h)) z)).symm⟩
  · intro p a b c d hab hbd hac hcd he x y z w hx hz hy
    apply (Hom.cancel_left (hq hbd).injective).mp
    rw [← Hom.assoc, ← hy, Hom.assoc, hs p q hab hbd hac hcd he,
      ← Hom.assoc, hz, Hom.assoc, hx, ← Hom.assoc (u q hbd),
      hu p q hab hbd hac hcd he, Hom.assoc]

omit ht [A.Tensor] in
theorem edge_fiber {S : RadDiag A pr} (hs : S.RadLaw) :
    EdgeLaw (fun a => (S.obj a).fiber) (fun p _ _ h => (S.rad p h).fiber) :=
  fun p q _ _ _ _ hab hbd hac hcd he =>
    congrArg Bundle.Hom.fiber (hs.rad_comm p q hab hbd hac hcd he)

theorem extend_generic
    {S : RadDiag A pr} (hs : S.RadLaw)
    (c : ℝ) (f : ∀ w : ℝ, c ≤ w → (S.obj w).fiber ⟶ₒ (T.obj w).fiber)
    (hf : ∀ p a b ha hb (h : a ≤ b),
      (f b hb).comp (S.rad p h).fiber = (T.rad p h).fiber.comp (f a ha)) :
    ∃ g : ∀ w, (S.obj w).fiber ⟶ₒ (T.obj w).fiber,
      (∀ p a b (h : a ≤ b),
        (g b).comp (S.rad p h).fiber = (T.rad p h).fiber.comp (g a)) ∧
      ∀ w h, g w = f w h := by
  obtain ⟨q⟩ := V.exists_prime
  exact extend_arrow (edge_fiber hs) (edge_fiber ht.toRadLaw) q
    (fun h => (ht.sharp q h).bijective) c f hf

theorem extend_cut
    (c : ℝ) (U : ∀ w : ℝ, c ≤ w → (T.obj w).Cut)
    (hu : ∀ p a b ha hb (h : a ≤ b), (T.rad p h).fiber.map (U a ha) = U b hb) :
    ∃ W : ∀ w, (T.obj w).Cut, (∀ p, T.Follows p W) ∧ (∀ w h, W w = U w h) := by
  obtain ⟨q⟩ := V.exists_prime
  have hh := diamond_extend (fun w => (T.obj w).Cut)
    (fun p _ _ h x y => (T.rad p h).fiber.map x = y) q
  obtain ⟨g,hg,he⟩ := hh
    (fun h y => ⟨_, Hom.map_comap_of_surjective (ht.sharp q h).bijective.surjective y⟩)
    (by
      intro p a b c d hab hbd hac hcd he x y z w hx hz hy
      have e : (T.rad q hbd).fiber.map ((T.rad p hab).fiber.map x) =
          (T.rad q hbd).fiber.map y := by
        rw [← Hom.comp_map, edge_fiber ht.toRadLaw p q hab hbd hac hcd he,
          Hom.comp_map, hx, hz, hy]
      have hi := (ht.sharp q hbd).bijective.injective
      rw [← Hom.comap_map_of_injective hi y, ← e, Hom.comap_map_of_injective hi]) c U hu
  exact ⟨g,fun p a b => hg p a b,he⟩

section
omit ht [A.Tensor]
variable {B D : A.Bundle} (f : B.fiber ⟶ₒ D.fiber)

theorem paid_graph {K : A.Bundle} {i : K ⟶ᵦ B} (hi : Bijective i.fiber)
    (hf : K.Integral D (f.comp i.fiber)) :
    (B ×ᵦ D).Good f.graph ∧ K.mass ≤ (B ×ᵦ D).price f.graph := by
  let j := i.prod hf.lift
  have hj : Injective j.fiber :=
    fun _ _ h => hi.injective (congrArg (B.fiber.fst D.fiber) h)
  have r : j.fiber.range = f.graph := by
    apply le_antisymm
    · intro _ hx
      obtain ⟨x,rfl⟩ := Hom.mem_range.mp hx
      exact Hom.mem_graph.mpr rfl
    · rintro ⟨x,y⟩ h
      obtain ⟨x,rfl⟩ := hi.surjective x
      exact Hom.mem_range.mpr ⟨x,Prod.ext rfl (Hom.mem_graph.mp h)⟩
  rw [← r]
  refine ⟨j.good_range, ?_⟩
  simpa only [Bundle.price_top, Hom.map_top] using
    j.price_le_map_of_injective hj ⊤

theorem pay_graph (hg : (B ×ᵦ D).Good f.graph) :
    (B ×ᵦ D).price f.graph ≤ B.mass ∧
    (B.mass ≤ (B ×ᵦ D).price f.graph → B.Integral D f) := by
  let j := (B ×ᵦ D).incl _ hg
  let i := B.fst D ∘ᵦ j
  let k := B.snd D ∘ᵦ j
  have sq : f.comp i.fiber = k.fiber := by
    ext x; exact Hom.mem_graph.mp x.2
  have hi : Bijective i.fiber := by
    constructor
    · intro x y hxy
      have ex : f (i.fiber x) = k.fiber x := Hom.mem_graph.mp x.2
      have ey : f (i.fiber y) = k.fiber y := Hom.mem_graph.mp y.2
      rw [hxy,ey] at ex
      exact Subtype.ext (Prod.ext hxy ex.symm)
    · intro x
      exact ⟨⟨⟨x,f x⟩,Hom.mem_graph.mpr rfl⟩,rfl⟩
  exact ⟨i.mass_le hi,fun h => i.integral_desc (i.bijective_obj hi h).surjective
    (by rw [sq]; exact k.integral)⟩

end

section
omit ht [A.Tensor] in
@[implicit_reducible]
def pair (S T : RadDiag A pr) : RadDiag A pr :=
  .mk (fun w => S.obj w ×ᵦ T.obj w)
    (fun p _ _ h => (S.rad p h).prodMap (T.rad p h))

theorem sharp_pair {S : RadDiag A pr} (hs : S.IsSharp V) : (pair S T).IsSharp V where
  sharp p _ _ h := sharp_prod (hs.sharp p h) (ht.sharp p h)
  rad_id p a := by
    change (S.rad p (le_refl a)).prodMap (T.rad p (le_refl a)) = _
    rw [hs.rad_id, ht.rad_id]
    exact Bundle.Hom.ext (Hom.ext fun _ => rfl)
  rad_comp p _ _ _ h k := by
    change _ = (S.rad p (h.trans k)).prodMap (T.rad p (h.trans k))
    rw [← hs.rad_comp _ h k, ← ht.rad_comp _ h k]
    exact Bundle.Hom.ext (Hom.ext fun _ => rfl)
  rad_comm p q _ _ _ _ h k l m e := by
    calc
      _ = (S.rad q k ∘ᵦ S.rad p h).prodMap (T.rad q k ∘ᵦ T.rad p h) :=
        Bundle.Hom.ext (Hom.ext fun _ => rfl)
      _ = _ := by
        rw [hs.rad_comm _ _ h k l m e, ht.rad_comm _ _ h k l m e]
        exact Bundle.Hom.ext (Hom.ext fun _ => rfl)

theorem integral_of_approx
    {S : RadDiag A pr} (hs : S.IsSharp V)
    (f : ∀ w, (S.obj w).fiber ⟶ₒ (T.obj w).fiber)
    (hf : ∀ p a b (h : a ≤ b),
      (f b).comp (S.rad p h).fiber = (T.rad p h).fiber.comp (f a))
    (hi : ∀ ε : ℝ, 0 < ε →
      ∃ (w : ℝ) (D : A.Bundle) (i : D ⟶ᵦ S.obj w), Bijective i.fiber ∧
        (S.obj w).mass - D.mass ≤ ε ∧ D.Integral (T.obj w) ((f w).comp i.fiber))
    (a : ℝ) : (S.obj a).Integral (T.obj a) (f a) := by
  let U : ∀ w, ((pair S T).obj w).Cut := fun w => (f w).graph
  have follow (p : pr) : (pair S T).Follows p U := by
    intro x y h
    have e (z) : f y ((S.rad p h).fiber z) = (T.rad p h).fiber (f x z) :=
      congrArg (fun k => k z) (hf p x y h)
    apply le_antisymm
    · rw [Hom.map_le]
      rintro ⟨z,w⟩ hw
      have he : f x z = w := Hom.mem_graph.mp hw
      subst w
      exact Hom.mem_graph.mpr (e z)
    · rintro ⟨z,w⟩ hw
      obtain ⟨z,rfl⟩ := (hs.sharp p h).bijective.surjective z
      refine Hom.mem_map.mpr ⟨⟨z,f x z⟩,Hom.mem_graph.mpr rfl,Prod.ext rfl ?_⟩
      exact (e z).symm.trans (Hom.mem_graph.mp hw)
  obtain ⟨q⟩ := V.exists_prime
  obtain ⟨p,hpq⟩ := V.exists_ne q
  have hu w : ((pair S T).obj w).Good (U w) := by
    obtain ⟨z,_,_,h,_,hf⟩ := hi 1 one_pos
    exact (good_iff (sharp_pair ht hs) (follow p) z w).mp (paid_graph _ h hf).1
  let c w := (S.obj w).mass
  let d w := ((pair S T).obj w).price (U w)
  apply (pay_graph (f a) (hu a)).2
  change c a ≤ d a
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨w,K,i,hb,hm,hf⟩ := hi (ε/2) (half_pos hε)
  let b := 2*w-a
  have e : w - a = b - w := by dsimp [b]; ring
  have ec : c w - c a = c b - c w := by
    unfold c
    rw [mass_affine hs a w, mass_affine hs w b, e]
  have ed : d w - d a = d b - d w := by
    have h := price_affine (sharp_pair ht hs) hpq hu (follow p) (follow q)
    unfold d
    rw [h a w, h w b, e]
  have lower : K.mass ≤ d w := (paid_graph _ hb hf).2
  have upper : d b ≤ c b := (pay_graph (f b) (hu b)).1
  change c w - K.mass ≤ _ at hm
  linarith only [ec, ed, hm, lower, upper]

end

end SlotProof
end OAI.NumberTheory.BSD
