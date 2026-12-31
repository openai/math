module

public import Mathlib.Data.ZMod.Basic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Monodromy
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tickets

/-!
# Boarding the carousel

The ticket system associated to a carousel is obtained by marking
an indicator vector in the permutation module.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Site Sh Filter Topology

namespace Carousel

variable {S : Site} {X U : Spc} {p q r q' : S.Pt X} {I J : Type 1}
variable (C : Carousel p I) (h : S.PathBase X)

@[simp] lemma ride_trans (a : Journey q r) (b : Journey r q') :
    C.ride h (a.trans b) = C.ride h b * C.ride h a := by
  unfold ride
  rw [← map_mul]
  congr 1
  ext; simp

@[simp] lemma ride_refl : C.ride h (.refl q) = 1 := by
  unfold ride
  rw [← map_one C.act]
  congr 1
  ext; simp

@[simp] lemma ride_route : C.ride h (h.route p q) = 1 := by
  unfold ride
  rw [← map_one C.act]
  congr 1
  ext; simp

variable [Finite I]

abbrev Signal := ULift.{1} (ZMod 2)

open Classical in
def light (i : I) : I → Signal := fun j => if j = i then 1 else 0

omit [Finite I] in
lemma light_inj : Function.Injective (light : I → _) := by
  intro i j e
  by_contra w
  simpa [light,w] using congrFun e i

lemma transport_light (a : Journey q r) (i : I) :
    a.map (C.lisse h Signal) (light i) = light (C.ride h a i) := by
  classical
  funext j
  exact (C.packet_transport h Signal a _ j).trans (if_congr ((C.ride h a).symm_apply_eq) rfl rfl)

def LitFrame (u : U ⟶ X) : Prop :=
  ∃ e : S.Pt U → Equiv.Perm I, ∀ i, (C.packet h Signal).Mem u (fun p => light (e p i))

lemma lit_near (q : S.Pt X) : q.Near (fun u => C.LitFrame h u) := by
  obtain ⟨_,v,hv,l,r,rfl⟩ := finLisse_iff.mp (C.lisse h Signal) q
  obtain ⟨_,w,hw,k,r,rfl⟩ := (h.refines.chart hv).near r
  let u := w ≫ v
  obtain ⟨_,_,s,m,b⟩ := l.base w
  refine ⟨_,u,S.comp hw hv,
    ⟨fun t => C.ride h ((k.route r t).push u), fun i => ?_⟩,r,rfl⟩
  obtain ⟨j,g⟩ := (b r).2 (light i)
  refine (congrArg _ (funext fun t => ?_)).mp (m j)
  have d := (k.route r t).section_eq ((C.lisse h Signal).pull u) (m j)
  change s j r = light i at g
  rw [g] at d
  exact d.symm.trans (C.transport_light h ((k.route r t).push u) _)

open NumberTheory.Langlands.AG.Space in
/-- The tickets of a carousel. A label at each probe is valid when
its indicator is a section of the packet. -/
def tickets (h : S.PathBase X) : Tickets S X I where
  Mem u s := (C.packet h Signal).Mem u (fun p => light (s p))
  pull m f := (C.packet h Signal).mem_pull m f
  mem_local {_ u s} := (C.packet h Signal).mem_local (u := u) (fun p => light (s p))
  agree m n := isOpen_iff_mem_nhds.mpr fun _ e =>
    (eventually_eq m n (congrArg light e)).mono fun _ e => light_inj e
  frames u q := by
    obtain ⟨_,v,hv,⟨e,m⟩,r,k⟩ := C.lit_near h (q.map u)
    obtain ⟨t,rfl,_⟩ := Pt.through k.symm
    refine ⟨_,_, S.fst u hv,
      ⟨fun r => e (r.map (pb.snd ..)), fun i => ?_⟩, t,rfl⟩
    rw [pb.condition]
    exact (C.packet h Signal).mem_pull (m i) _

lemma ride_section {u : U ⟶ X} {s} (hs : (C.tickets h).Mem u s)
    {q r} (a : Journey (S := S) q r) :
    C.ride h (a.push u) (s q) = s r :=
  light_inj ((C.transport_light _ _ _).symm.trans
    (a.section_eq ((C.lisse h Signal).pull u) hs))

/-- A continuous predicate on pairs of packet stalks obtained from one
on a label and a stalk of another finite locally constant sheaf. -/
lemma relation {F : Sh S X} (l : F.FinLisse)
    (P : ∀ q, I → F.pt q → Prop)
    (k : ∀ {q r} (a : Journey q r) i x, P _ (C.ride h a i) (a.map l x) ↔ P q i x)
    {u : U ⟶ X} {s t}
    (hs : (C.tickets h).Mem u s) (ht : F.Mem u t)
    (q) : ∀ᶠ r in 𝓝 q, P _ (s r) (t r) ↔ P _ (s q) (t q) := by
  have a : Addressable (F := C.packet h Signal) (H := F)
      (fun p x y _ => ∃ i, x = light i ∧ P p i y) := by
    refine (addressable_iff h.refines (C.lisse h Signal) l l).mpr ?_
    intro p q a x y z
    rw [(C.ride h a).surjective.exists]
    exact exists_congr fun i => by
      rw [k, ← transport_light, (a.map _).injective.eq_iff]
  have e (r) : (∃ i, light (s r) = light i ∧ P _ i (t r)) ↔ P _ (s r) (t r) := by
    simp [light_inj.eq_iff]
  change (C.packet h Signal).Mem u (fun p => light (s p)) at hs
  exact (a hs ht ht q).mono (fun r hr => (e r).symm.trans (hr.trans (e q)))

/-- An equivariant map of label sets preserves sections. -/
lemma mem_map {C' : Carousel p J} [Finite J] (f : I → J)
    (comm : ∀ a i, f (C.act a i) = C'.act a (f i))
    {u : U ⟶ X} {s} (hs : (C.tickets h).Mem u s) :
    (C'.tickets h).Mem u (fun q => f (s q)) := by
  change (C'.packet h Signal).Mem u (fun q => light (f (s q)))
  refine mem_of_open_eq _ (fun {_ g _} ht q e => ?_)
  exact (C.relation h (C'.lisse h Signal) (fun _ i y => light (f i) = y)
    (fun a i _ => by
      rw [show f (C.ride h a i) = C'.ride h a (f i) from comm _ i, ← transport_light,
        (a.map _).injective.eq_iff]) ((C.tickets h).pull hs g) ht q).mono
    (fun _ k => k.mpr e)

section

variable (M : Type 1) [AddCommGroup M] [Finite M]

lemma evaluation {u : U ⟶ X} {s t} (hs : (C.tickets h).Mem u s)
    (ht : (C.packet h M).Mem u t) (p) :
    ∀ᶠ q in 𝓝 p, t q (s q) = t p (s p) :=
  (C.relation h (C.lisse h M) (fun _ i f => f i = t p (s p)) (fun a i f =>
    iff_of_eq (congrArg (· = _) ((C.packet_transport h M a f _).trans (by
      rw [Equiv.symm_apply_apply]))))
    hs ht p).mono (fun _ k => k.mpr rfl)

lemma packet_mem_iff (u : U ⟶ X) (t : S.Pt U → I → M) :
    (C.packet h M).Mem u t ↔
      ∀ ⦃V⦄ (f : V ⟶ U) s, (C.tickets h).Mem (f ≫ u) s → ∀ p,
        ∀ᶠ q in 𝓝 p, t (q.map f) (s q) = t (p.map f) (s p) := by
  refine ⟨fun ht _ f _ hs => C.evaluation h M hs ((C.packet h M).mem_pull ht f), ?_⟩
  intro m
  refine mem_of_open_eq _ ?_
  intro V f r hr p hp
  obtain ⟨_,g,hg,⟨e,k⟩,q,rfl⟩ := (C.tickets h).frames (f ≫ u) p
  refine Pt.eventually_of_chart hg ?_
  have a i := m (g ≫ f) _ (k i) q
  have b i := C.evaluation h M (k i) ((C.packet h M).mem_pull hr g) q
  filter_upwards [eventually_all.mpr a, eventually_all.mpr b] with p a b
  funext i
  obtain ⟨i,rfl⟩ := (e p).surjective i
  exact (a i).trans ((congrFun hp _).trans (b i).symm)

end

end Carousel
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
