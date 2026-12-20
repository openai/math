module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutFiltration
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Exact

/-!
 # Lifting sections of the power-flat layers and geometric interpolation
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.ModSh

open Module Function

variable {k : Type} [Field k] {X Y : Scheme.{0}}
  {M M' : X.Mod} {N : Y.Mod} {π : X ⟶ Sp k} {n d m : ℕ}

/-- Acyclicity, with bound for dimension of sections. -/
structure SmallSections (M : X.Mod) (π : X ⟶ Sp k) (n : ℕ) : Prop where
  acyclic : M.Acyclic
  finite : letI := M.globModule π; Module.Finite k M.Sections
  dim : letI := M.globModule π; finrank k M.Sections ≤ n

namespace SmallSections

lemma equiv (h : M.SmallSections π n) (e : M.Equiv M') : M'.SmallSections π n := by
  let := M.globModule π
  let := M'.globModule π
  have := h.finite
  let l := LinearEquiv.ofBijective (e.toHom.sectionsOver π) (e.over _).bijective
  exact ⟨(acyclic_iff_of_bijective e.toHom (fun _ => (e _).bijective)).mp h.acyclic,
    Module.Finite.equiv l, l.finrank_eq ▸ h.dim⟩

lemma fwd {i : Y ⟶ X} [IsClosedImmersion i] (h : N.SmallSections (i ≫ π) n) :
    (N.fwd i).SmallSections π n := by
  let := N.globModule (i ≫ π)
  let := (N.fwd i).globModule π
  have := h.finite
  let l := LinearEquiv.ofBijective ((N.counit i).sectionsOver (π := π) rfl)
    (N.isPush_counit i).bijective_sections
  refine ⟨?_, Module.Finite.equiv l.symm, l.symm.finrank_eq ▸ h.dim⟩
  intro q hq
  have := h.acyclic q hq
  exact (bijective_counit_H_closed (i := i) (N := N) q).1.subsingleton

lemma mid {M'' : X.Mod} {f : M.Hom M'} {g : M'.Hom M''} (he : ShortExact f g)
    (hl : M.SmallSections π n) (hr : M''.SmallSections π d) :
    M'.SmallSections π (n+d) := by
  let := M.globModule π
  let := M'.globModule π
  let := M''.globModule π
  have := hl.finite
  have := hr.finite
  have ex : Exact (f.sectionsOver π) (g.sectionsOver π) := he.exact_on_sections
  have ht : Module.Finite k M'.Sections :=
    Module.Finite.of_exact ex (he.surjective_sections hl.acyclic)
  refine ⟨he.acyclic_mid hl.acyclic hr.acyclic, ht, ?_⟩
  rw [← (g.sectionsOver π).finrank_range_add_finrank_ker, ex.linearMap_ker_eq, add_comm]
  exact Nat.add_le_add ((LinearMap.finrank_range_le _).trans hl.dim)
    ((Submodule.finrank_le _).trans hr.dim)

lemma bot : (⊥ : M.Sub).mod.SmallSections π 0 := by
  let := (⊥ : M.Sub).mod.globModule π
  have hh := Sub.subsingleton_H_bot M 0
  have : Subsingleton (⊥ : M.Sub).mod.Sections :=
    (⊥ : M.Sub).mod.hZero.injective.subsingleton
  exact ⟨fun _ _ => Sub.subsingleton_H_bot .., inferInstance,
    le_of_eq finrank_zero_of_subsingleton⟩

end SmallSections

namespace PowFlat

variable {x : X.Raw} {L : X.Line} {i : Y ⟶ X}
  (h : M.PowFlat x m) (hx : L.Reg x) (hi : i.IsHypersurface x)
  {u : Map i.map𝒪 M N} (hu : u.IsBC)

include h hx hi hu

lemma smallSections (length : ℕ → ℕ)
    (hs : ∀ j < m, (N.twist (i.lineMap L ^ (-(j:ℤ)))).SmallSections (i ≫ π) (length j)) :
    M.SmallSections π (∑ j ∈ Finset.range m, length j) := by
  have := hi.closed
  suffices key : ∀ a ≤ m,
      (M.cutSub (x^a)).mod.SmallSections π (∑ j ∈ Finset.Ico a m, length j) by
    have e := key 0 (Nat.zero_le _)
    rw [pow_zero, cutSub_one, show Finset.Ico 0 m = Finset.range m by ext; simp] at e
    exact e.equiv (Sub.topEquiv M)
  intro a ha
  induction ha using Nat.decreasingInduction with
  | self =>
    rw [h.cutSub_last, Finset.Ico_self, Finset.sum_empty]
    exact .bot
  | of_succ a ha ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot ha, add_comm]
    obtain ⟨w,hw⟩ := h.shortExact_layer hx hi hu ha
    exact .mid hw ih (hs a ha).fwd

lemma lift_section
    (ha : ∀ a < m, (N.twist (i.lineMap L ^ (-(a:ℤ)))).Acyclic)
    {j : ℕ} (hj : j < m) :
    ∀ s : (N.twist (i.lineMap L ^ (-(j:ℤ)))).Sections,
      ∃ t : M.Sections, ∀ y : Y, ∃ v : M (i y),
        t (i y) () = x (i y)^j • v ∧ u y v = s y () := by
  rw [zpow_neg, zpow_natCast, ← map_pow, ← map_inv]
  let v : Map i.map𝒪 (M.twist (L^j)⁻¹) (N.twist (i.lineMap (L^j)⁻¹)) :=
    u.twist (L^j)⁻¹
  obtain ⟨w,e,hw⟩ := hi.shortExact_cutSub_layer hx (hx.pow j) (h.exact_layer hj)
    (show v.IsBC from hu)
  have hk : (M.cutSub (x^j * x)).mod.Acyclic := by
    rw [← pow_succ]
    intro q hq
    exact h.tail_vanish hx hi hu hj (fun a _ ham => ha a ham q hq)
  intro s
  obtain ⟨s,rfl⟩ := ((N.twist (i.lineMap (L^j)⁻¹)).isPush_counit i).bijective_sections.2 s
  obtain ⟨s,rfl⟩ := hw.surjective_sections hk s
  refine ⟨(M.cutSub (x^j)).subtype.sections s, fun y => ?_⟩
  obtain ⟨z,hz⟩ := M.cutOnto_surjective (hx.pow j) (i y) (s (i y) ())

  refine ⟨z, congrArg Subtype.val hz.symm, ?_⟩
  change v y z = (N.twist _).counit i y (w (i y) (s (i y) ()))
  rw [← v.counitMod_transpose, ← e, ← hz]
  rfl

end PowFlat

end OAI.NumberTheory.Transcendence.ModSh

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Node

open Coding

variable {k : Type} [Field k] {d : ℕ} {q : Setup d} {X Y : Scheme.{0}}
  {A : Node k d X} {M : X.Mod} {N : Y.Mod}

/-- Interpolation at the sites. -/
def Interpolates {I : Type} (M : X.Mod) (p : I → X) (t : (a : I) → X.Os (p a))
    (l : I → ℕ) : Prop :=
  ∀ v : (a : I) → M (p a),
    ∃ s : M.Sections, ∀ a, ∃ w, s (p a) () - v a = t a ^ l a • w

theorem Interpolates.equiv {I : Type} {p : I → X} {t : (a : I) → X.Os (p a)} {l : I → ℕ}
    {M' : X.Mod} (h : Interpolates M p t l) (e : M.Equiv M') :
    Interpolates M' p t l := by
  intro v'
  choose v hv using fun a => (e (p a)).surjective (v' a)
  obtain ⟨s,hs⟩ := h v
  refine ⟨e.toHom.sections s, fun a => ?_⟩
  obtain ⟨w,hw⟩ := hs a
  refine ⟨e (p a) w, ?_⟩
  rw [← LinearEquiv.map_smul, ← hw, map_sub, hv]
  rfl

lemma interpolate_power {I : Type} (p : I → Y) (t : I → X.Raw) (l : I → ℕ)
    {x : X.Raw} {m : ℕ} {L : X.Line} {i : Y ⟶ X}
    (h : M.PowFlat x m) (hx : L.Reg x) (hi : i.IsHypersurface x)
    {u : ModSh.Map i.map𝒪 M N} (hu : u.IsBC)
    (ha : ∀ a < m, (N.twist (i.lineMap L ^ (-(a:ℤ)))).Acyclic)
    {j : ℕ} (hj : j < m)
    (hp : Interpolates (N.twist (i.lineMap L ^ (-(j:ℤ)))) p
      (fun a => i.rawMap (t a) (p a)) l)
    (b : I → X) (hb : ∀ a, i (p a) = b a) (v : (a : I) → M (b a)) :
    ∃ s : M.Sections, ∀ a, ∃ y z,
      s (b a) () - x (b a)^j • v a =
        x (b a)^(j+1) • y + (x (b a)^j * t a (b a)^l a) • z := by
  obtain rfl : b = fun a => i (p a) := (funext hb).symm
  obtain ⟨s,hs⟩ := hp (fun a => u (p a) (v a))
  obtain ⟨s',hs'⟩ := h.lift_section hx hi hu ha hj s
  refine ⟨s', fun a => ?_⟩
  obtain ⟨w,ew,hw⟩ := hs' (p a)
  obtain ⟨z,hz⟩ := hs a
  have := hi.closed
  obtain ⟨z,rfl⟩ := hu.surjective_stalk_closed (p a) z
  obtain ⟨y,hy⟩ := (hi.exact_stalk hu (p a)
      (w - v a - t a (i (p a)) ^ l a • z)).mp (by
    rw [map_sub, map_sub, hw, LinearMap.map_smulₛₗ, map_pow]
    exact sub_eq_zero.mpr hz)
  refine ⟨y,z,?_⟩
  dsimp only
  rw [ew, ← smul_sub, pow_succ, mul_smul, mul_smul, ← smul_add]
  exact congrArg (_ • ·) (sub_eq_iff_eq_add.mp hy.symm)

theorem layer (p : Coding.Site d → Y)
    {L : X.Line} {i : Y ⟶ X}
    (hb : ∀ a, i (p a) = A.point a)
    (h : M.PowFlat A.x q.m) (hx : L.Reg A.x) (hi : i.IsHypersurface A.x)
    {u : ModSh.Map i.map𝒪 M N} (hu : u.IsBC)
    (ha : ∀ a < q.m, (N.twist (i.lineMap L ^ (-(a:ℤ)))).Acyclic)
    (hp : ∀ j < q.m, ∀ l, (∑ a, l a) ≤ d * (q.s - j) - q.c →
      Interpolates (N.twist (i.lineMap L ^ (-(j:ℤ)))) p
        (fun a => i.rawMap (A.t a) (p a)) l) :
    (A.code q M).Layer q := by
  intro j hj l hl v
  choose w hw using fun a => (A.spot a).surj_proj q.B _ (v a)
  obtain ⟨s,hs⟩ := interpolate_power p A.t l h hx hi hu ha hj (hp j hj l hl) A.point hb w
  refine ⟨s, fun a => ?_⟩
  obtain ⟨y,z,e⟩ := hs a
  let := M.stalkModule A.π (A.point a)
  let r := (A.spot a).proj q.B (M (A.point a))
  rw [ev, ← hw]
  apply Submodule.mem_sup.mpr
  refine ⟨_,⟨r y,rfl⟩, _,⟨r z,rfl⟩,?_⟩
  unfold r
  erw [Spot.x_pow_proj (A.spot a) q.B _ _ y, Spot.mon_proj (A.spot a) q.B _ _ _ z,
    Spot.x_pow_proj (A.spot a) q.B _ _ (w a), ← map_add, ← map_sub]
  exact congrArg _ e.symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Node
