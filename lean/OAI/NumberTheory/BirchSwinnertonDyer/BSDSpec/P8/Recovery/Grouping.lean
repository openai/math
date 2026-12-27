module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Factors
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Aug.Lift

/-! # Grouping the embeddings using ordinary characters -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.P8.Recovery

open scoped Classical

variable {m : Mark} {k : Type} [Field k]
variable {N : Type} [Field N] [NumberField N]
local notation "Y" => N →ₐ[ℚ] Ω

namespace Orbit

variable (m) (d : N →ₐ[ℚ] Ω)

def O : Set (N →ₐ[ℚ] Ω) := Set.range fun u : m.J => send u d

lemma mem : d ∈ O m d := ⟨1,rfl⟩

instance : Nonempty (O m d) := ⟨⟨d, mem m d⟩⟩

lemma iff (u : m.J) (x : Y) : send u x ∈ O m d ↔ x ∈ O m d :=
  ⟨fun ⟨v,h⟩ => ⟨u⁻¹ * v, (send u).symm_apply_eq.mpr h⟩,
    fun ⟨v,h⟩ => ⟨u * v, congrArg (send u) h⟩⟩

def perm : m.J →* Equiv.Perm (O m d) where
  toFun u := (send u).subtypePerm (iff m d u)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma transitive (a b : O m d) : ∃ u, perm m d u a = b := by
  obtain ⟨_, u, rfl⟩ := a
  obtain ⟨_, v, rfl⟩ := b
  exact ⟨v * u⁻¹, Subtype.ext (congrArg (send v) ((send u).symm_apply_apply d))⟩

variable (κ : Type)

/-- Use the all-ones coefficient. -/
def paint : Aug.V k (O m d) →ₗ[k] ((Y × κ) → k) :=
  LinearMap.pi fun s => if h : s.1 ∈ O m d then
    (LinearMap.proj ⟨s.1,h⟩).comp (Aug.V k (O m d)).subtype else 0

lemma paint_inj [Nonempty κ] : Function.Injective (paint (k := k) m d κ) := by
  intro x y h
  refine Subtype.ext (funext fun a => ?_)
  have eq := congrFun h (a, Classical.ofNonempty)
  rw [paint, LinearMap.pi_apply, LinearMap.pi_apply, _root_.dite_eq_left a.prop] at eq
  exact eq

lemma paint_action (u : m.J) (x : Aug.V k (O m d)) :
    paint m d κ (Aug.std (perm m d u) x) =
    Aug.perm (slots m N κ u) (paint m d κ x) := by
  funext s
  obtain ⟨⟨a,l⟩,rfl⟩ := (slots m N κ u).surjective s
  rw [Aug.perm_at, show slots m N κ u (a,l) = (send u a,l) from rfl, paint, LinearMap.pi_apply, LinearMap.pi_apply]
  by_cases h : a ∈ O m d
  · rw [_root_.dite_eq_left ((iff m d u a).mpr h), _root_.dite_eq_left h]
    exact Aug.at_std (perm m d u) x ⟨a,h⟩
  · rw [_root_.dite_eq_right (mt (iff m d u a).mp h), _root_.dite_eq_right h]
    rfl

end Orbit

variable {K : Base} [NumberField K]
  {M : Type} [Field M] [NumberField M] [Algebra K M]
  {ι : Type}

local notation "X" => M →ₐ[ℚ] Ω
local notation "C" => G ⧸ K.fixingSubgroup
local notation "S" => M →ₐ[K] Ω

variable (le : m.J ≤ K.fixingSubgroup)

def standard (c : C) (l : ι) :
    ((X × ι) → k) →ₗ[k] Aug.V k (M →ₐ[K] Ω) :=
  Aug.center ∘ₗ LinearMap.pi (fun i => LinearMap.proj (chart c i,l))

lemma standard_action (c : C) (l : ι) (u : m.J) (x : (X × ι) → k) :
    standard c l (Aug.perm (slots m M ι u) x) =
    Aug.std (factor M le c.out u) (standard c l x) := by
  rw [standard, LinearMap.comp_apply, LinearMap.comp_apply, ← Aug.center_perm]
  apply congrArg
  funext j
  obtain ⟨i,rfl⟩ := (factor M le c.out u).surjective j
  rw [Aug.perm_at]
  change Aug.perm (slots m M ι u) x (chart c (factor M le c.out u i),l) = x (chart c i,l)
  rw [← send_chart]
  exact Aug.perm_at (slots m M ι u) x (chart c i,l)

variable [CharZero k]

include le in
lemma standard_detect (x : (X × ι) → k)
    (h : ∀ (c : C) l, standard c l x = 0) (u : m.J) :
    Aug.perm (slots m M ι u) x = x := by
  funext t
  obtain ⟨⟨a,l⟩,rfl⟩ := (slots m M ι u).surjective t
  obtain ⟨c,i,rfl⟩ := chart_surj (K := K) a
  rw [Aug.perm_at]
  change _ = x (send u (chart c i),l)
  rw [send_chart le]
  have : Nonempty (M →ₐ[K] Ω) := ⟨i⟩
  have eq : (standard c l x).val i = (standard c l x).val (factor M le c.out u i) := by rw [h]; rfl
  rw [standard, LinearMap.comp_apply] at eq
  have h' := Aug.center_same.mp eq
  exact h'

lemma match_one (s : SymmetricExtension m K M) (d : Y) [Nontrivial (Orbit.O m d)]
    (f : Aug.V k (Orbit.O m d) →ₗ[k] ((X × ι) → k))
    (inj : Function.Injective f)
    (comm : ∀ g x, f (Aug.std (Orbit.perm m d g) x) =
      Aug.perm (slots m M ι g) (f x)) :
    ∃ c : C, Nonempty (Aug.Match (factor M le c.out) (Orbit.perm m d)) := by
  have := s.nt
  obtain ⟨h,free⟩ := s.many_cycle le
  let P (c : C) (l : ι) : Aug.Projection (k := k) (S) (Aug.player (Orbit.perm m d)) h :=
    ⟨_, s.onto le c.out, free c, standard c l ∘ₗ f,
      fun g x => by rw [LinearMap.comp_apply, Aug.player, comm, standard_action le, LinearMap.comp_apply]⟩
  have seen (x : Aug.V k (Orbit.O m d)) (hx : x ≠ 0) : ∃ c l, (P c l).map x ≠ 0 := by
    by_contra! e
    refine hx (Aug.zero_of_const _ ?_)
    intro i j
    obtain ⟨g, rfl⟩ := Orbit.transitive m d j i
    have eq := Aug.at_std (Orbit.perm m d g) x j
    rwa [inj ((comm g x).trans (standard_detect le _ e g))] at eq
  have vis : Aug.Visible (k := k) (S) (Aug.player (Orbit.perm m d)) h :=
    fun x hx => by
      obtain ⟨c,l,ne⟩ := seen x hx
      exact ⟨_,ne⟩
  obtain ⟨a,b,ab⟩ := exists_pair_ne (Orbit.O m d)
  obtain ⟨c,l,ne⟩ := seen (Aug.diff a b) (by
    intro h
    have := congr($(h).val a)
    simp [Aug.diff, ab] at this)
  have bij := Aug.Projection.bijective _ vis (P c l) ne
  exact ⟨c, Aug.matching _ _ (s.onto le c.out) s.size (LinearEquiv.ofBijective _ bij)
    (P c l).intertwines (Orbit.transitive m d)⟩

variable {κ : Type} [Nonempty κ]

variable (m M N) in
/-- G-equivariant matching, bijective on each J-orbit. -/
structure Matching where
  f : (N →ₐ[ℚ] Ω) → (M →ₐ[ℚ] Ω)
  equiv (g : G) (d) : f (send g d) = send g (f d)
  fiber (d) (u : m.J) : send u d = d ↔ send u (f d) = f d

include le in
lemma match_all (s : SymmetricExtension m K M)
    (active : ∀ d : Y, Nontrivial (Orbit.O m d))
    (e : ((Y × κ) → k) ≃ₗ[k] ((X × ι) → k))
    (he : ∀ g x, e (Aug.perm (slots m N κ g) x) = Aug.perm (slots m M ι g) (e x)) :
    Nonempty (Matching m N M) := by
  have h (d : Y) : ∃ x : X, ∀ u : m.J, send u d = d ↔ send u x = x := by
    have := active d
    obtain ⟨c,⟨z⟩⟩ := match_one le s d (e.toLinearMap ∘ₗ Orbit.paint m d κ)
      (e.injective.comp (Orbit.paint_inj m d κ)) (by
        intro g x; rw [LinearMap.comp_apply, Orbit.paint_action]; exact he _ _)
    obtain ⟨i,hi⟩ := z.e.surjective ⟨d,Orbit.mem m d⟩
    refine ⟨chart c i, fun u => ?_⟩
    rw [send_chart_eq le, ← z.e.injective.eq_iff, z.equiv, hi]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  choose f hf using h

  exact ⟨⟨f, fun g d => s.unique le _ _ (fun u => by rw [← hf, send_conj, send_conj, hf]), hf⟩⟩

end BSDSpec.P8.Recovery

namespace BSDSpec.P8.Recovery
open Module
open scoped Classical
variable {m : Mark}
variable {k : Type} [Field k]
  {W : Type} [AddCommGroup W] [Module k W] {ρ : G →* Module.End k W}
variable {K L : Base} {M N : Type} [Field M] [Algebra K M] [Field N] [Algebra L N]
  {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

variable [NumberField K] [NumberField M] [NumberField L] [NumberField N]
  [FiniteDimensional k A] [FiniteDimensional k B] [Nontrivial A] [Nontrivial B]

lemma Scene.matching (S : Scene ρ K M A) (t : S.frame.Marked m)
    (U : Scene ρ L N B) (calm : U.frame.Calm m) : Nonempty (Matching m N M) := by
  let ι := Fin (finrank k A)
  let κ := Fin (finrank k B)
  let a : A ≃ₗ[k] (ι → k) := (finBasis k A).equivFun
  let b : B ≃ₗ[k] (κ → k) := (finBasis k B).equivFun
  have : Nonempty κ := ⟨⟨0, finrank_pos⟩⟩

  have active (d : N →ₐ[ℚ] Ω) : Nontrivial (Orbit.O m d) := by
    suffices ∃ v : m.J, send v d ≠ d by
      obtain ⟨v,hv⟩ := this
      exact ⟨⟨⟨_,v,rfl⟩,⟨_,Orbit.mem m d⟩,fun e => hv (congrArg Subtype.val e)⟩⟩
    by_contra! e
    obtain ⟨τ, ⟨z⟩⟩ := t.sym.edge
    let u : m.J := ⟨τ, m.iJ z.inertia⟩
    have hz : slots m N κ u = 1 := by
      refine Equiv.ext ?_
      rintro ⟨d',l⟩
      obtain ⟨g,rfl⟩ := send_surj d d'
      exact Prod.ext ((send_conj g u d).mpr (e _)) rfl
    apply t.active z
    refine AddMonoidHom.ext fun x => sub_eq_zero.mpr (Eq.symm ((U.flatten b).injective ?_))
    change U.flatten b (ρ u x) = _
    rw [U.permutes b calm, hz]
    rfl

  let e := (U.flatten b).symm.trans (S.flatten a)
  have he (g : m.J) (x) : e (Aug.perm (slots m N κ g) x) = Aug.perm (slots m M ι g) (e x) := by
    obtain ⟨y,rfl⟩ := (U.flatten b).surjective x
    rw [← U.permutes b calm]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact S.permutes a t.toCalm g y

  by_cases char : CharZero k
  · exact match_all t.le t.sym active e he
  · obtain ⟨f,hf⟩ := Aug.lift _ _ e he
    exact match_all t.le t.sym active f hf

end BSDSpec.P8.Recovery

/-! ## From matched orbits to the field diagram -/
namespace BSDSpec.P8.Recovery

open scoped Classical

variable {m : Mark}
variable {k : Type} [Field k]
  {W : Type} [AddCommGroup W] [Module k W] {ρ : G →* Module.End k W}
variable {K L : Base} {M N : Type} [Field M] [Algebra K M] [Field N] [Algebra L N]
  {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

local notation "H" => K.fixingSubgroup
local notation "H'" => L.fixingSubgroup
local notation "letter" => M →ₐ[K] Ω
local notation "index" => N →ₐ[L] Ω

lemma le_iff_fix : L ≤ K ↔ K.fixingSubgroup ≤ L.fixingSubgroup := by
  rw [← IntermediateField.le_iff_le, InfiniteGalois.fixedField_fixingSubgroup]

namespace Mark

variable (m) (T : Base)

lemma unram_fix : m.J ≤ (m.unramified T).fixingSubgroup :=
  (IntermediateField.le_iff_le _ _).mp inf_le_right

lemma fixing_unramified [FiniteDimensional ℚ T] :
    (m.unramified T).fixingSubgroup = m.J ⊔ T.fixingSubgroup := by
  let P := m.J ⊔ T.fixingSubgroup
  have e : m.unramified T = IntermediateField.fixedField P := by
    refine le_antisymm ((IntermediateField.le_iff_le _ _).mpr (sup_le
      (m.unram_fix T) (le_iff_fix.mp inf_le_left))) (le_inf (le_iff_fix.mpr ?_) ?_)
    · exact le_sup_right.trans ((IntermediateField.le_iff_le P _).mp le_rfl)
    · exact (IntermediateField.le_iff_le _ _).mpr (le_sup_left.trans
        ((IntermediateField.le_iff_le P _).mp le_rfl))
  have hc : IsClosed (P : Set G) := P.isClosed_of_isOpen (P.isOpen_of_mem_nhds
    (Filter.mem_of_superset (T.fixingSubgroup_isOpen.mem_nhds T.fixingSubgroup.one_mem)
      (show T.fixingSubgroup ≤ P from le_sup_right)))
  rw [e]
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨P, hc⟩

lemma decomposition [FiniteDimensional ℚ T] (g : G)
    (hg : g ∈ (m.unramified T).fixingSubgroup) :
    ∃ u : m.J, ∃ v ∈ T.fixingSubgroup, (u : G) * v = g := by
  rw [m.fixing_unramified] at hg
  obtain ⟨_, hu, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  exact ⟨⟨_, hu⟩, v, hv, rfl⟩

lemma card_eq {X Y Z : Type} [Fintype Y] [Fintype Z] (f : X → Y) (g : X → Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) :
    Fintype.card Y = Fintype.card Z := by
  choose s hs using hf
  refine Fintype.card_congr (Equiv.ofBijective (fun y => g (s y)) ⟨fun a b e => ?_, ?_⟩)
  · simpa only [hs] using ((h (s a) (s b)).mpr e)
  · intro z
    obtain ⟨x, rfl⟩ := hg z
    exact ⟨f x, (h _ _).mp (hs _)⟩

end Mark

variable [NumberField N]
lemma base_unram (le : m.J ≤ L.fixingSubgroup) (i : L →ₐ[ℚ] Ω) :
    i.fieldRange ≤ IntermediateField.fixedField m.J := by
  let g : G := AlgEquiv.ofBijective (i.liftNormal Ω) (AlgHom.normal_bijective ℚ Ω Ω _)
  refine (IntermediateField.le_iff_le _ _).mpr (fun u hu => ?_)
  rw [IntermediateField.mem_fixingSubgroup_iff]
  rintro _ ⟨x, rfl⟩
  change u (i x) = i x
  rw [← show g x = i x from i.liftNormal_commutes Ω x]
  exact g.symm_apply_eq.mp ((show g⁻¹ * u * g ∈ H' from le (by
    simpa using (inferInstance : m.J.Normal).conj_mem u hu g⁻¹)) x)

scoped instance fieldNumber (d : N →ₐ[ℚ] Ω) : NumberField d.fieldRange where
  to_finiteDimensional := (AlgEquiv.ofInjectiveField d).toLinearEquiv.finiteDimensional

/-- Pullback square of embedding sets, expressed using the marked points.
`Emb(T)` is identified with the product `Emb(F) × Emb(M)` over `Emb(K)`:
* `base` gives the (pointed equivariant) map to `Emb(K)`;
* `inject` identifies the stabilizer of the marked pair;
* `surject` says every pair over the marked embedding of F is a translate
  of the marked pair (sufficient since G acts transitively on `Emb(F)`). -/
structure Pullback (j : M →ₐ[K] Ω) (F T : Base) : Prop where
  base : F.fixingSubgroup ≤ K.fixingSubgroup
  inject : T.fixingSubgroup = F.fixingSubgroup ⊓ (image j).fixingSubgroup
  surject (i : M →ₐ[K] Ω) :
    ∃ g : F.fixingSubgroup, move (Subgroup.inclusion base g) j = i

namespace Pullback

variable {j : M →ₐ[K] Ω} {F T : Base} (z : Pullback j F T)
include z

lemma compositum : T = F ⊔ image j := by
  apply fix_inj
  dsimp only
  rw [z.inject, IntermediateField.fixingSubgroup_sup]

lemma size [FiniteDimensional ℚ T] [FiniteDimensional K M] (le : F ≤ T) :
    degree le = Module.finrank K M := by
  let := inclusionAlg le
  have : FiniteDimensional F T := FiniteDimensional.right ℚ F T
  have : IsScalarTower F T Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := IsScalarTower.toAlgHom F T Ω
  change Module.finrank F T = Module.finrank K M
  rw [← AlgHom.card _ _ Ω, ← AlgHom.card _ _ Ω]
  refine Mark.card_eq (fun g => move g e) (fun g => move (Subgroup.inclusion z.base g) j)
    (move_transitive e) z.surject (fun a b => ?_)
  rw [← play_apply, ← play_apply, ← play_apply, ← play_apply]
  rw [← (play F T b).symm_apply_eq,
    ← (play K M (Subgroup.inclusion z.base b)).symm_apply_eq]
  change move (b⁻¹ * a) e = e ↔ move (Subgroup.inclusion z.base (b⁻¹ * a)) j = j
  have h : image e = T := by
    ext x
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  rw [move_eq, move_eq, h, z.inject]
  exact and_iff_right (b⁻¹ * a).property

end Pullback

variable [NumberField M]

lemma Matching.pullback
    (p : Matching m N M) (le : m.J ≤ K.fixingSubgroup) (s : SymmetricExtension m K M)
    (j : M →ₐ[K] Ω) :
    ∃ d : N →ₐ[ℚ] Ω, Pullback j (m.unramified d.fieldRange) d.fieldRange := by
  obtain ⟨d,hd⟩ : ∃ d, p.f d = j.restrictScalars ℚ := by
    let x : N →ₐ[ℚ] Ω := IsAlgClosed.lift
    obtain ⟨g,hg⟩ := send_surj (p.f x) (j.restrictScalars ℚ)
    exact ⟨_,(p.equiv g x).trans hg⟩
  let T := d.fieldRange
  let F := m.unramified T
  have fix (g : G) : send g (p.f d) = p.f d ↔ g ∈ (image j).fixingSubgroup := by
    rw [hd,send_eq]; rfl
  have incl : T.fixingSubgroup ≤ (image j).fixingSubgroup :=
    fun g h => (fix g).mp (by rw [← p.equiv, (send_eq g d).mpr h])
  have base : F.fixingSubgroup ≤ K.fixingSubgroup := by
    unfold F; rw [m.fixing_unramified T]
    exact sup_le le (incl.trans fixing_le)
  refine ⟨d, base, le_antisymm (le_inf (le_iff_fix.mp inf_le_left) incl) ?_, ?_⟩
  · rintro g ⟨hg,h⟩
    obtain ⟨u,v,hv,rfl⟩ := m.decomposition T g hg
    have hu := ((image j).fixingSubgroup.mul_mem_cancel_right (incl hv)).mp h
    exact T.fixingSubgroup.mul_mem ((send_eq _ _).mp ((p.fiber d u).mpr ((fix u).mpr hu))) hv
  · intro i
    obtain ⟨u,hu,h⟩ := s.fill (Equiv.swap j i)
    exact ⟨⟨u,m.unram_fix T hu⟩, show move u j = i from
      (by rw [← play_apply, h, Equiv.swap_apply_left])⟩

lemma Scene.diagram [NumberField K] [NumberField L]
    [FiniteDimensional k A] [FiniteDimensional k B]
    [Nontrivial A] [Nontrivial B]
    (S : Scene ρ K M A) (t : S.frame.Marked m)
    (U : Scene ρ L N B) (calm : U.frame.Calm m) (j : letter) :
    ∃ d : N →ₐ[ℚ] Ω, Diagram m L j d := by
  obtain ⟨p⟩ := S.matching t U calm
  obtain ⟨d,z⟩ := p.pullback t.le t.sym j
  refine ⟨d, le_iff_fix.mpr z.base,
    le_inf ?_ (base_unram calm.le _), z.compositum, z.size _⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨algebraMap L N x,rfl⟩

end BSDSpec.P8.Recovery

end OAI.NumberTheory.BirchSwinnertonDyer
