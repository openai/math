import OAI.Geometry.Manifold.Gluing.ClosedSpan
import OAI.Topology.HermitianLine.Degree

/-!
Suspension across an interval gives the compactly supported phase class and its behavior under
restriction.
-/

/-! Functoriality lemmas for compact-support cohomology splitting after multiplying by a circle. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

variable {X Y : Type} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] {n : ℕ}

lemma pull_const_one {p : Y} {hp : IsProperMap (fun _ : X => p)} (z : Hc Y 1) :
    pull hp 1 z = 0 := by
  have hc : CompactSpace X :=
    ⟨by simpa using hp.isCompact_preimage (isCompact_singleton (x := p))⟩
  let f : X → Unit := fun _ => ()
  let g : Unit → Y := fun _ => p
  have hf : IsProperMap f := continuous_const.isProperMap
  have hg : IsProperMap g := continuous_const.isProperMap
  change pull (hg.comp hf) 1 z = 0
  rw [pull_comp hf hg, (Hc.discrete 0).allEq (pull hg 1 z) 0, map_zero]

lemma push_comp_eq {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {f : X → Y} {g : Y → Z} {k : X → Z}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    {hk : IsOpenEmbedding k} (e : k = g ∘ f)
    (x : Hc X n) : push hk n x = push hg n (push hf n x) := by
  subst k
  exact push_comp hf hg x

lemma pull_comp_eq {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {f : X → Y} {g : Y → Z} {k : X → Z}
    (hf : IsProperMap f) (hg : IsProperMap g)
    {hk : IsProperMap k} (e : k = g ∘ f)
    (x : Hc Z n) : pull hk n x = pull hf n (pull hg n x) := by
  subst k
  exact pull_comp hf hg x

lemma push_snd {f : X → Y} (hf : IsOpenEmbedding f) (z : Hc X n) :
    push (IsOpenEmbedding.id.prodMap hf) n
        (pull (isProperMap_snd_of_compactSpace (X := Circle)) n z) =
      pull isProperMap_snd_of_compactSpace n (push hf n z) := by
  symm
  refine base_change (isProperMap_snd_of_compactSpace (X := Circle))
    (IsOpenEmbedding.id.prodMap hf) hf isProperMap_snd_of_compactSpace rfl ?_ z
  rintro ⟨q, y⟩ ⟨x, ex⟩
  exact ⟨(q, x), Prod.ext rfl ex⟩

variable [LocallyCompactSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] {f : X → Y}

lemma push_angular (hn : n < 2) (hf : IsOpenEmbedding f)
    (x : Hc X n) (y : Hc X (n+1)) :
    push (IsOpenEmbedding.id.prodMap hf) (n+1) (angular hn (x, y)) =
      angular hn (push hf n x, push hf (n+1) y) := by
  rw [angular_apply, map_add, angular_apply, suspend_push, push_snd, ← push_comp]
  rw [push_comp_eq (IsOpenEmbedding.id.prodMap hf) (arc_open.prodMap .id) rfl]

lemma pull_angular (hn : n < 2) (hf : IsProperMap f)
    (x : Hc Y n) (y : Hc Y (n+1)) :
    pull (isProperMap_id.prodMap hf) (n+1) (angular hn (x, y)) =
      angular hn (pull hf n x, pull hf (n+1) y) := by
  rw [angular_apply, map_add, angular_apply, suspend_pull]
  congr 1
  · refine base_change (isProperMap_id.prodMap hf)
      (arc_open.prodMap .id) (arc_open.prodMap .id)
      (isProperMap_id.prodMap hf) rfl ?_ _
    rintro ⟨q, z⟩ ⟨⟨t, w⟩, eq⟩
    exact ⟨(t, z), Prod.ext (show arc t = q from congrArg Prod.fst eq) rfl⟩
  · rw [← pull_comp]
    exact pull_comp (isProperMap_snd_of_compactSpace (X := Circle)) hf y

lemma slice_angular (hn : n < 2) (x : Hc X n) (y : Hc X (n+1)) :
    pull (proper_slice antipode) (n+1) (angular hn (x, y)) = y := by
  rw [angular_apply, map_add, pull_push_zero, zero_add]
  · exact slice_snd _ y
  · intro z
    rw [arc_prod_pair.range_eq_compl]
    exact fun e => e ⟨_, rfl⟩

lemma string_angular (x : Hc X 0) (y : Hc X 1) (p : X) :
    winding (pull ((continuous_id.prodMk (continuous_const (y := p))).isProperMap) 1
      (angular (by decide) (x,y))) = number x p := by
  rw [angular_apply, map_add]
  rw [← pull_comp, pull_const_one, add_zero]
  rw [base_change (proper_verticalLine p) arc_open _ _ rfl]
  · rw [winding_push, degree_suspend]
  · rintro q ⟨⟨t, w⟩, eq⟩
    exact ⟨t, congrArg Prod.fst eq⟩

lemma bijective_snd (hn : n < 2) (h : Subsingleton (Hc X n)) :
    Bijective (pull (isProperMap_snd_of_compactSpace (X := Circle) (Y := X)) (n+1)) := by
  refine ⟨?_, ?_⟩
  · exact (show LeftInverse _ _ from slice_snd antipode).injective
  · intro z
    obtain ⟨⟨x, y⟩, rfl⟩ := (angular hn).surjective z
    rw [angular_apply, h.allEq x 0, map_zero, map_zero, zero_add]
    exact ⟨y, rfl⟩

def restrict (hn : n < 2) (h : Subsingleton (Hc X n)) :
    Hc (Circle × X) (n+1) ≃+ Hc X (n+1) :=
  (AddEquiv.ofBijective _ (bijective_snd hn h)).symm

lemma restrict_snd (hn : n < 2) (h : Subsingleton (Hc X n)) (x : Hc X (n+1)) :
    restrict hn h (pull isProperMap_snd_of_compactSpace _ x) = x :=
  (restrict hn h).apply_symm_apply x

lemma restrict_eq (hn : n < 2) (h : Subsingleton (Hc X n)) (y : Hc (Circle × X) (n+1))
    (p : Circle) : restrict hn h y = pull (proper_slice p) (n+1) y := by
  obtain ⟨x, rfl⟩ := (bijective_snd hn h).2 y
  rw [restrict_snd, slice_snd]

end VertexCharge

end

end OAI.Geometry.ExoticSphere

/-! Suspension for band (`bandSuspension`), oriented with radial coordinate (last) first. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Set Function Filter TopologicalSpace _root_.Topology

open Manifold.Gluing

section
open Real

private def bandMap (t : ℝ) : Band :=
  ⟨angle t / π,⟨by rw [lt_div_iff₀ pi_pos,neg_one_mul]; exact (angle_mem t).1,
    by rw [div_lt_iff₀ pi_pos,one_mul]; exact (angle_mem t).2⟩⟩

def bandOrderIso : ℝ ≃o Band :=
  StrictMono.orderIsoOfSurjective bandMap
    (fun _ _ h => (div_lt_div_iff_of_pos_right pi_pos).mpr (angle_mono h)) (by
      intro z
      have lo : -π < z.val * π := by
        simpa using mul_lt_mul_of_pos_right z.property.1 pi_pos
      have hi : z.val * π < π := by
        simpa using mul_lt_mul_of_pos_right z.property.2 pi_pos
      refine ⟨tan (z.val * π / 2), Subtype.ext ?_⟩
      dsimp only [bandMap, angle]
      rw [arctan_tan (by linarith) (by linarith), div_eq_iff pi_pos.ne']
      ring)

def bandHomeomorph : ℝ ≃ₜ Band := bandOrderIso.toHomeomorph

lemma bandHomeomorph_val (t) : (bandHomeomorph t).val = angle t / π := rfl

end

def bandProdHomeomorph (X : Type*) [TopologicalSpace X] : ℝ × X ≃ₜ X × Band :=
  (bandHomeomorph.prodCongr (Homeomorph.refl X)).trans (Homeomorph.prodComm _ _)

variable {X Y : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y]
  {n : ℕ}

def bandSuspension (hn : n < 2) : Hc X n ≃+ Hc (X × Band) (n+1) :=
  (suspend hn).trans (homeomorphEquiv (bandProdHomeomorph X) _)

lemma bandSuspension_0 : Subsingleton (Hc (X × Band) 0) :=
  ⟨fun _ _ => (homeomorphEquiv (bandProdHomeomorph X) 0).symm.injective (real_zero.allEq _ _)⟩

lemma bandSuspension_push (hn : n < 2) {f : X → Y} (hf : IsOpenEmbedding f)
    (z : Hc X n) :
    bandSuspension hn (push hf n z) =
      push (hf.prodMap .id) _ (bandSuspension hn z) := by
  simp only [bandSuspension, AddEquiv.trans_apply, suspend_push, tr_eq_push]
  rw [← push_comp]
  exact push_comp_eq (bandProdHomeomorph X).isOpenEmbedding (hf.prodMap .id) rfl _

lemma bandSuspension_pull (hn : n < 2) {f : X → Y} (hf : IsProperMap f)
    (z : Hc Y n) :
    bandSuspension hn (pull hf n z) =
      pull (hf.prodMap isProperMap_id) _ (bandSuspension hn z) := by
  simp only [bandSuspension, AddEquiv.trans_apply, suspend_pull, tr_eq_pull]
  rw [← pull_comp]
  exact pull_comp_eq (hf.prodMap isProperMap_id) (bandProdHomeomorph Y).symm.isProperMap rfl _

structure OrientedBandEmbedding (p : Band → Band) (s : ℤ) : Prop where
  emb : IsOpenEmbedding p
  dir : (StrictMono p ∧ s = 1) ∨ (StrictAnti p ∧ s = -1)

variable {p : Band → Band} {s : ℤ}

lemma monoR_open {g : ℝ → ℝ} (cg : Continuous g) (mg : StrictMono g) :
    IsOpenEmbedding g :=
  let h := (Homeomorph.prodComm Unit ℝ).trans (Homeomorph.prodPUnit ℝ)
  h.isOpenEmbedding.comp
    ((skew_mono (T := Unit) (cg.comp continuous_snd)
      (fun _ => mg)).comp h.symm.isOpenEmbedding)

lemma band_open (cp : Continuous p) (mp : StrictMono p ∨ StrictAnti p) :
    IsOpenEmbedding p := by
  let g := bandHomeomorph.symm ∘ p ∘ bandHomeomorph
  have cg : Continuous g := bandHomeomorph.symm.continuous.comp (cp.comp bandHomeomorph.continuous)
  have og : IsOpenEmbedding g := by
    rcases mp with mp | mp
    · exact monoR_open cg
        (fun _ _ h => bandOrderIso.symm.strictMono (mp (bandOrderIso.strictMono h)))
    rw [show g = Neg.neg ∘ (fun x => -g x) from funext fun x => (neg_neg _).symm]
    exact (Homeomorph.neg ℝ).isOpenEmbedding.comp
      (monoR_open cg.neg
        (fun _ _ h => neg_lt_neg (bandOrderIso.symm.strictMono (mp (bandOrderIso.strictMono h)))))
  have eq : p = bandHomeomorph ∘ g ∘ bandHomeomorph.symm := by funext z; simp [g]
  rw [eq]
  exact bandHomeomorph.isOpenEmbedding.comp (og.comp bandHomeomorph.symm.isOpenEmbedding)

lemma orientedBandEmbedding_pos (cp : Continuous p) (mp : StrictMono p) :
    OrientedBandEmbedding p 1 := ⟨band_open cp (.inl mp), .inl ⟨mp, rfl⟩⟩

lemma orientedBandEmbedding_neg (cp : Continuous p) (mp : StrictAnti p) :
    OrientedBandEmbedding p (-1) := ⟨band_open cp (.inr mp), .inr ⟨mp, rfl⟩⟩

lemma band_push (hp : OrientedBandEmbedding p s) (z : Hc (X × Band) n) :
    push (IsOpenEmbedding.id.prodMap hp.emb) n z = s • z := by
  obtain ⟨y, rfl⟩ := (homeomorphEquiv (bandProdHomeomorph X) n).surjective z
  rw [tr_eq_push, ← push_comp]
  let g := bandHomeomorph.symm ∘ p ∘ bandHomeomorph
  have hg : IsOpenEmbedding g := bandHomeomorph.symm.isOpenEmbedding.comp
    (hp.emb.comp bandHomeomorph.isOpenEmbedding)
  have eq : Prod.map id p ∘ bandProdHomeomorph X =
      bandProdHomeomorph X ∘ Prod.map g id := by
    funext q
    exact Prod.ext rfl (bandHomeomorph.apply_symm_apply _).symm
  rw [push_comp_eq (hg.prodMap .id) (bandProdHomeomorph X).isOpenEmbedding eq]
  rcases hp.dir with ⟨mp,rfl⟩|⟨mp,rfl⟩
  · rw [mono_push_prod hg (fun _ _ h => bandOrderIso.symm.strictMono
          (mp (bandOrderIso.strictMono h))),
        one_smul]
  · rw [anti_push_prod hg (fun _ _ h => bandOrderIso.symm.strictMono
          (mp (bandOrderIso.strictMono h))),
        map_neg, neg_smul, one_smul]

lemma bandSuspension_push_orientedBandEmbedding (hn : n < 2) {f : X → Y} (hf : IsOpenEmbedding f)
    (hp : OrientedBandEmbedding p s) (z : Hc X n) :
    push (hf.prodMap hp.emb) (n+1) (bandSuspension hn z) =
      bandSuspension hn (s • push hf n z) := by
  rw [push_comp_eq (hf.prodMap .id) (IsOpenEmbedding.id.prodMap hp.emb) rfl,
      band_push hp, ← bandSuspension_push, map_zsmul]

variable [CompactSpace X] [ConnectedSpace X]
  [CompactSpace Y] [ConnectedSpace Y]

def bandSuspensionPhaseClass : Hc (X × Band) 1 ≃+ ℤ :=
  (bandSuspension (by decide)).symm.trans (atPoint (Classical.ofNonempty : X))

lemma bandSuspensionPhaseClass_bandSuspension (x : Hc X 0) (q : X) :
    bandSuspensionPhaseClass (bandSuspension (by decide) x) = number x q := by
  rw [bandSuspensionPhaseClass, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, atPoint_apply,
      number_const x _ q]

lemma bandSuspensionPhaseClass_pull {f : X → Y} (hf : IsProperMap f) (z : Hc (Y × Band) 1) :
    bandSuspensionPhaseClass (pull (hf.prodMap isProperMap_id) 1 z) =
      bandSuspensionPhaseClass z := by
  let q : X := Classical.ofNonempty
  obtain ⟨x, rfl⟩ := (bandSuspension (by decide)).surjective z
  rw [← bandSuspension_pull _ hf, bandSuspensionPhaseClass_bandSuspension _ q,
      bandSuspensionPhaseClass_bandSuspension _ (f q)]
  rw [number_pull]; rfl

omit [LocallyCompactSpace X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X] in
lemma string_bandHomeomorph (q : X) : IsProperMap (fun t => (q, bandHomeomorph t)) :=
  (proper_slice q).comp bandHomeomorph.isProperMap

lemma bandSuspensionPhaseClass_degree (q : X) (z : Hc (X × Band) 1) :
    bandSuspensionPhaseClass z = degree (pull (string_bandHomeomorph q) 1 z) := by
  obtain ⟨x, rfl⟩ := (bandSuspension (by decide)).surjective z
  rw [bandSuspensionPhaseClass_bandSuspension _ q, bandSuspension, AddEquiv.trans_apply, tr_eq_push,
      pull_comp_eq (proper_verticalLine q) (bandProdHomeomorph X).isProperMap rfl,
      pull_push, degree_suspend]

lemma bandSuspensionPhaseClass_push {f : X → Y} (hf : IsOpenEmbedding f)
    (hp : OrientedBandEmbedding p s) (z : Hc (X × Band) 1) :
    bandSuspensionPhaseClass (push (hf.prodMap hp.emb) 1 z) = s * bandSuspensionPhaseClass z := by
  rw [push_comp_eq (IsOpenEmbedding.id.prodMap hp.emb) (hf.prodMap .id) rfl,
      ← bandSuspensionPhaseClass_pull hf.continuous.isProperMap, pull_push, band_push hp,
      map_zsmul, smul_eq_mul]

lemma bandSuspensionPhaseClass_eq (q : X) {z : Hc (X × Band) 1}
    {u : X × Band → Circle} (hu : IsPhase u z)
    {b : Band → ℝ} (hb : Continuous b)
    (he : ∀ w, Circle.exp (b w) = u (q, w))
    (h₀ : b =ᶠ[atBot] 0) {a : ℤ} (h₁ : b =ᶠ[atTop] (fun _ => tau a)) :
    bandSuspensionPhaseClass z = a := by
  rw [bandSuspensionPhaseClass_degree q]
  exact (hu.pull (string_bandHomeomorph q)).degree_eq
    (hb.comp bandHomeomorph.continuous) (funext fun _ => he _)
    (h₀.comp_tendsto bandOrderIso.tendsto_atBot)
    (h₁.comp_tendsto bandOrderIso.tendsto_atTop)

end VertexCharge

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace VertexCharge
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Manifold.Gluing
open Set Function Filter TopologicalSpace _root_.Topology

variable {X : Type} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
lemma open_slot (x : X) {f : ℝ → Circle}
    (h : IsOpenEmbedding (Prod.map f (id : X → X))) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap
    (h.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).fst
    (fun a b e => congrArg Prod.fst
      (h.injective (a₁ := (a, x)) (a₂ := (b, x)) (Prod.ext e rfl))) ?_
  intro U hu
  have e : f '' U = (Prod.fst ∘ Prod.map f (id : X → X)) '' (U ×ˢ univ) := by
    ext
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(a, x), ⟨ha, trivial⟩, rfl⟩
    · rintro ⟨⟨a, _⟩, ha, rfl⟩
      exact ⟨a, ha.1, rfl⟩
  rw [e]
  exact (isOpenMap_fst.comp h.isOpenMap) _ (hu.prod isOpen_univ)

variable [LocallyCompactSpace X] [SecondCountableTopology X]

lemma arc_split (n : ℕ) :
    ∃ r : Hc (Circle × X) n →+ Hc (ℝ × X) n,
      LeftInverse r (push (arc_open.prodMap .id) n) := by
  let e := (arc_prod_pair (X := X)).retract isProperMap_snd_of_compactSpace rfl n
  refine ⟨(AddMonoidHom.fst _ _).comp e.symm.toAddMonoidHom, ?_⟩
  intro y
  have h : e (y, 0) = push (arc_open.prodMap .id) n y := by
    change push _ n y + pull isProperMap_snd_of_compactSpace n 0 = _
    rw [map_zero, add_zero]
  rw [← h]
  change (e.symm _).1 = _
  rw [AddEquiv.symm_apply_apply]

lemma stretch_involutive {g : ℝ → ℝ} (hg : IsOpenEmbedding g) (n : ℕ) :
    Involutive (push (hg.prodMap (.id (X := X))) n) := by
  intro x
  rcases hg.continuous.strictMono_of_inj hg.injective with h|h
  · rw [mono_push_prod hg h, mono_push_prod hg h]
  rw [anti_push_prod hg h, anti_push_prod hg h, neg_neg]

lemma slot0_split {f : ℝ → Circle} (hf : IsOpenEmbedding f) (n : ℕ) :
    ∃ r : Hc (Circle × X) n →+ Hc (ℝ × X) n,
      LeftInverse r (push (hf.prodMap .id) n) := by
  obtain ⟨z, hz⟩ : (range f)ᶜ.Nonempty := by
    by_contra h
    have c : IsCompact (univ : Set ℝ) := by
      rw [hf.isEmbedding.isCompact_iff, image_univ, show range f = univ from
        eq_univ_of_forall fun y => Classical.byContradiction fun hy => h ⟨y, hy⟩]
      exact isCompact_univ
    obtain ⟨a, ha⟩ := c.bddAbove
    exact (lt_add_one a).not_ge (ha (mem_univ _))
  let e := Homeomorph.mulLeft (antipode / z)
  have ez : e z = antipode := div_mul_cancel ..
  have hs (t : ℝ) : e (f t) ∈ range arc := by
    rw [range_arc, ← ez]
    exact fun eq => hz ⟨t, e.injective eq⟩
  choose g eq using hs
  have eq : arc ∘ g = e ∘ f := funext eq
  have hg : IsOpenEmbedding g := .of_comp _ arc_open (eq ▸ e.isOpenEmbedding.comp hf)
  obtain ⟨r, hr⟩ := arc_split (X := X) n
  refine ⟨(push (hg.prodMap .id) n).comp
    (r.comp (push (e.isOpenEmbedding.prodMap .id) n)), ?_⟩
  intro y
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← push_comp,
    push_comp_eq (hg.prodMap .id) (arc_open.prodMap .id)
      (show Prod.map e id ∘ Prod.map f (id : X → X) = _ from
        funext fun p => Prod.ext (congrFun eq.symm p.1) rfl),
    hr, stretch_involutive hg]

lemma slot_split (x : X) {j : X × Band → Circle × X} (hj : IsOpenEmbedding j)
    (f : Band → Circle) (eq : ∀ p w, j (p, w) = (f w, p)) (n : ℕ) :
    ∃ r : Hc (Circle × X) n →+ Hc (X × Band) n, LeftInverse r (push hj n) := by
  have ej : j ∘ bandProdHomeomorph X = Prod.map (f ∘ bandHomeomorph) id := funext fun _ => eq _ _
  have he := hj.comp (bandProdHomeomorph X).isOpenEmbedding
  rw [ej] at he
  have hf := open_slot x he
  obtain ⟨r, hr⟩ := slot0_split (X := X) hf n
  refine ⟨(homeomorphEquiv (bandProdHomeomorph X) n).toAddMonoidHom.comp r, ?_⟩
  intro y
  obtain ⟨z, rfl⟩ := (homeomorphEquiv (bandProdHomeomorph X) n).surjective y
  rw [AddMonoidHom.comp_apply]
  refine congrArg (homeomorphEquiv (bandProdHomeomorph X) n) ?_
  rw [tr_eq_push, ← push_comp, push_congr ej, hr]
  exact he

end VertexCharge

end

end OAI.Geometry.ExoticSphere
