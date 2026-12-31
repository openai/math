module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.ScanOps

/-!
# Strict tests from a continuous null profile

At fixed positive depths a,b, take a continuous null-profile cut.
On phase pairs where a leg sees value strictly exceeding a+b/u,
pass to compact rectangular neighborhoods. On each such patch,
the profile shift lands (modulo zero) in the rectangular kernel,
by the corner rule and invisibility of the auxiliary shifts.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands

open Section Fam _root_.MeasureTheory Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {p : Nat.Primes} {J : Gap F} {c : Corners F}
  {sym : F.Aut → Prop} {j : (p : Nat.Primes) → PhasePair G p → Gap F}


local notation "C" => B.corner p

private lemma patch {W : Fam (C).D} {K k}
    (q : Scan (F := W) (p := p) K k)
    (split : SplitRules B p (fun d => W.cut d)) {f : (C).score.null} (hf : 0 ≤ f)
    {s t : Set (Phase G p)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {a b} (ha : 0 < a) (hb : 0 < b) (h : StrictPatch B p f s t a b) :
    ∀ᵐ z ∂(legMeasure G p), z ∈ s ×ˢ t →
      ∀ x, k z (W.cut ((C).relP f) x) (W.rect p a b x) = 0 := by
  obtain ⟨v,hv,d,hd,hvd⟩ := (C).far_prime p ((C).mass (B.patch hs a))
  obtain ⟨w,hw,e,he,hwe⟩ := (C).far_prime p ((C).mass (B.patch ht b))
  filter_upwards [q.far false hv hd,q.far true hw he,
    q.axial_uniform false (B.patch hs a),q.axial_uniform true (B.patch ht b)]
    with z h₁ h₂ h₃ h₄ hz x
  refine (k z).zero_trans (h₂ _) ((k z).zero_trans (h₁ _) ?_)
  rw [← W.cut_add _ ((C).relP f), ← W.cut_add, ← add_assoc, W.rect_pole]
  refine (k z).zero_trans ((k z).zero (split.rectangle _ hf hs ht ha hb h
    (((C).prime v).nonneg (Mask.const.nonneg hd))
    (((C).prime w).nonneg (Mask.const.nonneg he)) hvd hwe x)) ?_
  simp [show z.1 ∈ s from hz.1, show z.2 ∈ t from hz.2] at h₃ h₄
  exact (k z).sup_zero.mpr ⟨(k z).zero_trans (h₃ x) ((k z).zero le_sup_left),
    (k z).zero_trans (h₄ x) ((k z).zero le_sup_right)⟩

/-- Local-to-global for ae assertions. -/
lemma ae_locale {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] {μ : Measure α} {p q : α → Prop}
    (h : ∀ x, p x → ∃ s ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ s → q y) :
    ∀ᵐ y ∂μ, p y → q y := by
  choose s hn hs using (fun x : {x // p x} => h x x.prop)
  obtain ⟨t,ht,e⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x => interior (s x)) (fun _ => isOpen_interior)
  filter_upwards [ae_ball_iff ht |>.mpr (fun x _ => hs x)] with y hy hp
  have k : y ∈ ⋃ x ∈ t, interior (s x) :=
    e.symm ▸ Set.mem_iUnion.mpr ⟨⟨y,hp⟩, mem_interior_iff_mem_nhds.mpr (hn ⟨y,hp⟩)⟩
  obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp k
  exact hy x hx (interior_subset hxy)

variable [SecondCountableTopology G] [T2Space G]
local notation "leg" => phaseLeg (B.phi p)

lemma Survey.open_test (q : Survey c sym J j) {f : B.score.null} (hf : 0 ≤ f)
    (cont : Continuous (⇑(f : Age G))) (hp : p ∈ B.good)
    {a b} (ha : 0 < a) (hb : 0 < b) (n : ℤ) :
    ∀ᵐ z ∂(legMeasure G p), a + b / Age.u (leg n z) < f.val (leg n z) →
      ∀ x, j p z (F.cut (B.relP f) x) (F.rect p a b x) = 0 := by
  have lc : LocallyCompactSpace (Phase G p) := by
    refine IsLocallyClosed.locallyCompactSpace ?_
    have ht : Continuous (fun y : TimeGroup G => y.1.toAdd) := by fun_prop
    exact ⟨_,_,isOpen_Iio.preimage ht, isClosed_Ici.preimage ht,
      show phaseSet G p = (fun y => y.1.toAdd) ⁻¹' Set.Iio (logPrime p) ∩
        (fun y => y.1.toAdd) ⁻¹' Set.Ici 0 from Set.ext fun _ => and_comm⟩
  refine ae_locale fun z hz => ?_
  obtain ⟨ε,he,he'⟩ := exists_between (sub_pos.mpr hz)
  let U := {y | a + b / Age.u y + ε < f.val y}
  have ho : IsOpen U := isOpen_lt (by fun_prop (disch := exact fun _ => (Age.u_pos _).ne')) cont
  have hz' : leg n ⁻¹' U ∈ 𝓝 z := (ho.preimage (continuous_phaseLeg ..)).mem_nhds
    (by change _ + ε < _; linarith only [he'])
  obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp hz'
  obtain ⟨s',hs',ss,ks⟩ := lc.local_compact_nhds _ _ hs
  obtain ⟨t',ht',st,kt⟩ := lc.local_compact_nhds _ _ ht
  refine ⟨_, prod_mem_nhds hs' ht', ?_⟩
  have strict : StrictPatch B p f s' t' a b :=
    ⟨ks,kt,n,U,ε,ho,he, (Set.prod_mono ss st).trans h, fun _ h => le_of_lt h⟩
  let d := c.atPrime ⟨p,hp⟩
  obtain ⟨K,k,q',e⟩ := q.corner ⟨p,hp⟩
  filter_upwards [patch q' d.split hf ks.measurableSet kt.measurableSet ha hb strict]
    with y hy hm x
  have heq : B.pushP p (B.relP f) = (C).relP f := Subtype.ext (B.push_rel p f.val)
  rw [← e y _ _, d.inc.cut, heq, Fam.rect, SupHomClass.map_sup, d.monoCut, d.monoCut]
  exact hy hm (d.inc.hom x)

end OAI.NumberTheory.Langlands.BlochKato.Transverse
