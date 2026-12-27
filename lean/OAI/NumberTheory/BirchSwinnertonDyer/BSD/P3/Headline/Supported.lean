module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationShard


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open Raw Stars

/-- Support condition on windows of a star. -/
def Supported (K : Subgroup G) (a : Spokes) : Prop :=
  ∀ i, a.Leaf i → ∀ g ∉ K, a.wind i g = 0

namespace Supported

variable {m n : Node} {live : Set ℝ} {K : Subgroup G}
  {C D : Type*} [Category* C] [Category* D]

/-- Sub-domain of supported windows. -/
def on (K : Subgroup G) (n : Node) (live : Set ℝ) (a : Spokes) :=
  n.Ok live a ∧ Supported K a

theorem on_le : on K n live ≤ n.Ok live := fun _ h => h.1

variable {a b : Spokes}

theorem relative {x} (s : Supported K a) (h : Good a x) {i j} (hi : i ∈ a.face)
    (hj : j ∈ a.face) : x i * (x j)⁻¹ ∈ K := by
  have t {k} (hk : k ∈ a.face) : x k * (x a.root)⁻¹ ∈ K := by
    obtain rfl | e := eq_or_ne k a.root
    · simp
    · by_contra miss
      exact h k ⟨hk,e⟩ (s k ⟨hk,e⟩ _ miss)
  simpa using K.mul_mem (t hi) (K.inv_mem (t hj))

/-- Restrict each window to K. -/
def cut (K : Subgroup G) (a : Spokes) : Spokes := by
  classical
  exact a.shrink (fun i g => if g ∈ K then a.wind i g else 0) (a.face.erase a.root)

@[simp] lemma cut_face : (cut K a).face = a.face := rfl
@[simp] lemma cut_root : (cut K a).root = a.root := rfl

open Classical in
theorem cut_leaf {i} (hi : a.Leaf i) (g) :
    (cut K a).wind i g = if g ∈ K then a.wind i g else 0 := by
  rw [cut, Aster.shrink_wind, _root_.ite_eq_left (Finset.mem_erase.mpr ⟨hi.2,hi.1⟩)]

theorem le_cut : a ≤ cut K a :=
  Aster.le_root (by simp) rfl (fun _ hi g => by rw [cut_leaf hi]; split <;> simp)

theorem cut_supported : Supported K (cut K a) := by
  intro i hi g hg
  rw [cut_leaf (show a.Leaf i from hi), _root_.ite_eq_right hg]

theorem cut_le (h : a ≤ b) (s : Supported K b) : cut K a ≤ b := by
  refine ⟨h.1, fun x hx => ⟨(h.2 hx).1, fun i hi => ?_⟩⟩
  have ht : a.Leaf i := hi
  rw [cut_leaf ht, cut_root, _root_.ite_eq_left (s.relative (Good.of_mask hx) (h.1 ht.1) (h.1 a.root_mem))]
  exact (h.2 hx).2 i ht

theorem cut_mono (K) : Monotone (cut K) :=
  fun _ _ h => cut_le (h.trans le_cut) cut_supported

theorem cut_trim (e : n.Hue (· ∈ K)) :
    Trim (fun _ => (⟨_,e⟩ : ShardTint n)) (a.face.erase a.root) a (cut K a) where
  face := rfl
  root := rfl
  leaf _ hi := (Finset.mem_erase.mp hi).symm
  yes _ hi := by rw [cut, Aster.shrink_wind, _root_.ite_eq_left hi]; rfl
  no _ hi := by rw [cut, Aster.shrink_wind, _root_.ite_eq_right hi]

abbrev out (b : Subtype (on K n live)) : n.Site live := ⟨b.1, b.2.left⟩

abbrev onto (e : n.Hue (· ∈ K)) (a : n.Site live) : Subtype (on K n live) :=
  ⟨{ a.1 with wind := (cut K a.1).wind }, (cut_trim e).ok a.2, cut_supported⟩

abbrev shrink (e : n.Hue (· ∈ K)) (a : n.Site live) : a ⟶ out (onto e a) :=
  homOfLE le_cut

section Reduce

variable (e : n.Hue (· ∈ K)) {X : n.Site live ⥤ D}

theorem extend (i : ∀ a, IsIso (X.map (shrink e a)))
    (p : Finset ℝ → Prop) {T}
    (x : ∀ b : Subtype (on K n live), p b.1.face → (T ⟶ X.obj (out b)))
    (hx : ∀ b b' (f : out b ⟶ out b') (h h'), x b h ≫ X.map f = x b' h') :
    ∃ y : ∀ a, p a.1.face → (T ⟶ X.obj a),
      (∀ b h, y (out b) h = x b h) ∧
      (∀ {a a'} (f : a ⟶ a') (h h'), y a h ≫ X.map f = y a' h') := by
  refine ⟨fun a h => x (onto e a) h ≫ inv (X.map (shrink e a)), ?_, ?_⟩
  · intro b h
    rw [IsIso.comp_inv_eq, hx b (onto e (out b)) _ h h]
  · intro a a' f h h'
    rw [Category.assoc, IsIso.eq_comp_inv, ← hx (onto e a) (onto e a')
      (homOfLE (cut_mono K (leOfHom f))) h h']
    rw [Category.assoc, Category.assoc]
    congr 1
    rw [IsIso.inv_comp_eq, ← X.map_comp, ← X.map_comp]
    congr 1

/-- Same face diagram and projections present formal faces on supported
windows if restriction is iso under shrinking to K. -/
abbrev limit (i : ∀ a, IsIso (X.map (shrink e a))) (F : FaceLimit X) :
    FaceLimit ((restrict (on_le (K := K))).obj X) where
  diagram := F.diagram
  proj b := F.proj (out b)
  map_proj h b := F.map_proj h (out b)
  proj_map {s b b'} f := F.proj_map (homOfLE (leOfHom f) : out b ⟶ out b')
  hom_ext {s _ _ _} h := F.hom_ext fun a ha => by
    rw [← cancel_mono (X.map (shrink e a))]
    rw [Category.assoc, Category.assoc, F.proj_map]
    exact h _ ha
  liftExists {s _} x hx := by
    obtain ⟨y, hy, nat⟩ := extend e i (· = s) x
      (fun b b' f => hx (homOfLE (leOfHom f) : b ⟶ b'))
    obtain ⟨l,hl⟩ := F.liftExists y nat
    exact ⟨l, fun b h => (hl (out b) h).trans (hy b h)⟩
  postExists {s} hs {_} x hx := by
    obtain ⟨y, hy, nat⟩ := extend e i (s ⊆ ·) x
      (fun b b' f h _ => hx (homOfLE (leOfHom f) : b ⟶ b') h)
    obtain ⟨l,hl⟩ := F.postExists hs y (fun f h => nat f h _)
    exact ⟨l, fun b h => (hl (out b) h).trans (hy b h)⟩

end Reduce

variable [Abelian C]
variable (X : Station n) (P : Venue live C n)

open SharedCat

theorem isIso_shrink (p : Subdivision (P.plain X.A)) (a : n.Site live) :
    IsIso ((X.transport.system P).map (shrink X.seat.tint.hue a)) := by
  let b := out (onto X.seat.tint.hue a)
  let f : a ⟶ b := shrink X.seat.tint.hue a
  let h : Trim (fun _ => X.seat.tint) _ a.val b.val := cut_trim X.seat.tint.hue
  obtain ⟨j, r, factor⟩ := P.trim h X.transport.A p
  have fac : X.transport.arrow P (leOfHom f) ≫ j = X.transport.projector P a := by
    rw [Transport.arrow, Category.assoc]
    apply factor _ (X.transport.label a.val.root_mem a.val.root_mem)
    intro x _ ne i hi
    have hit : X.seat.Hit a.val.face x := by
      by_contra miss
      exact ne ((X.transport_turn a.val.root_mem x).trans (X.seat.marker_miss _ miss))
    have e := X.seat.hit_union a.val.root_mem a.val.face x
    rw [Finset.union_idempotent] at e
    exact (e.mp hit).2 i (Finset.mem_erase.mp hi).2
  change IsIso ((X.transport.system P).map f)
  refine ⟨(X.transport.split P b).ι ≫ j ≫ (X.transport.split P a).π, ?_, ?_⟩
  · rw [Transport.map_ι_assoc, ← Category.assoc _ j, fac, IdemSplit.e_π, IdemSplit.ι_π]
  · rw [Category.assoc, Category.assoc, Transport.π_map_fixed _ _ f rfl,
      ← Category.assoc j, r, Category.id_comp, IdemSplit.ι_π]

variable [HasZeroMorphisms D] {F : C ⥤ D}

/-- **Station faces computed on supported windows.** Same face diagram and
projections present the formal faces for stars of a narrower domain m
on windows supported on the seat subgroup K. Requires only that K is
an allowed color-test on m. -/
abbrev station (p : Subdivision (P.plain X.A)) (mn : m ≤ n)
    (e : m.Hue (· ∈ X.seat.K)) (f : Fold F (X.transport.system P)) :
    FaceLimit ((restrict (on_le (K := X.seat.K))).obj
      ((narrow mn).obj (X.transport.system P) ⋙ F)) :=
  limit e (X := (narrow mn).obj (X.transport.system P) ⋙ F)
    (fun a => by
      have := isIso_shrink X P p (upSite mn a)
      exact inferInstanceAs (IsIso (F.map ((X.transport.system P).map
        (shrink X.seat.tint.hue (upSite mn a))))))
    (f.narrowTo mn).limit

/-- On supported windows, the projector is just the root marker.

For Laurent in geographic this is the root place-cell projector,
by `geographic.hit_laur_iff` on the singleton root.
For mero this is the identity (below).
-/
theorem projector (a : n.Site live) (h : Supported X.seat.K a.val) :
    X.transport.projector P a =
      P.act a (X.seat.marker {a.val.root} X.A) := by
  refine P.act_ext _ (X.transport.label a.val.root_mem a.val.root_mem)
    ((X.seat.label_marker ..).mono le_rfl (Finset.singleton_subset_iff.mpr a.val.root_mem))
    (fun x hx => ?_)
  rw [X.transport_turn a.val.root_mem]
  have t := X.seat.hit_union (Finset.mem_singleton_self a.val.root) a.val.face x
  rw [Finset.singleton_union, Finset.insert_eq_of_mem a.val.root_mem] at t
  by_cases e : X.seat.Hit {a.val.root} x
  · rw [X.seat.marker_hit _ (t.mpr ⟨e, fun _ hi => h.relative hx hi a.val.root_mem⟩),
      X.seat.marker_hit _ e]
  · rw [X.seat.marker_miss _ (fun h => e (t.mp h).1), X.seat.marker_miss _ e]

theorem projector_glob (a : n.Site live) (h : Supported X.seat.K a.val)
    (top : n.dec = ⊤) :
    X.transport.projector P a = 𝟙 _ := by
  rw [projector X P a h, P.act_eq (g := fun _ => 𝟙 _)]
  · simp
  · intro x
    apply X.seat.marker_hit
    exact Seat.hit_iff.mpr ⟨(x a.val.root)⁻¹, by rw [top]; trivial, by simp⟩

end Supported

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline
