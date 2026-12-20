module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Flip
public import OAI.NumberTheory.ShaFiniteness.Tensor.Block

/-! Closed regions on the atlas. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Atlas
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob} {M : Type 1} [RankLat M]
  (D : Atlas base M)

def region (S : Set α) : CompleteSublattice M :=
  D.hor.closed {s | (s : Set α) ⊆ S} ⟨∅, by simp⟩ (by
    intro s hs t ht
    exact ⟨s ∪ t, by simp [Set.union_subset hs ht],
      Finset.subset_union_left, Finset.subset_union_right⟩)

def On (S : Set α) (x : F M) : Prop := Lives (D.region S) x

variable {S T : Set α}

theorem in_region {s : Finset α} (sub : (s : Set α) ⊆ S) (x : D.Cell s) :
    D.hor.inc s x ∈ D.region S :=
  subset_closure ⟨s, sub, x, rfl⟩

theorem region_ind {p : M → Prop} (cl : IsClosed {x | p x})
    (step : ∀ s : Finset α, (s : Set α) ⊆ S → ∀ x, p (D.hor.inc s x)) {x}
    (hx : x ∈ D.region S) : p x :=
  closure_minimal (by rintro _ ⟨s, hs, y, rfl⟩; exact step s hs y) cl hx

theorem region_mono : Monotone D.region :=
  fun _ _ h => closure_mono (D.hor.region_mono fun _ hs => Set.Subset.trans hs h)

theorem region_indep (dj : Disjoint S T) {x y : M}
    (hx : x ∈ D.region S) (hy : y ∈ D.region T) :
    len (x ⊓ y) = len x * len y := by
  refine D.region_ind (p := fun x => len (x ⊓ y) = len x * len y)
    (isClosed_eq (continuous_len.comp (continuous_id.inf continuous_const))
      (continuous_len.mul continuous_const)) ?_ hx
  intro s hs x
  refine D.region_ind (p := fun y =>
    len (D.hor.inc s x ⊓ y) = len (D.hor.inc s x) * len y)
    (isClosed_eq (continuous_len.comp (continuous_const.inf continuous_id))
      (continuous_const.mul continuous_len)) ?_ hy
  intro t ht y
  exact D.indep (Finset.disjoint_coe.mp (dj.mono hs ht)) x y

include D in
theorem total_one : total M = 1 := by
  have h := (D.hor.embed ∅).len_eq ⊤
  rw [(D.hor.embed ∅).top, one_mul] at h
  exact h.trans (NC.total_one (D.pos ∅))

/-- Group addresses by numbered rails. -/
def block (rail : α → ℕ) : BlockSystem M where
  total_eq := D.total_one
  lattice U := D.region (rail ⁻¹' U)
  mono _ _ h := D.region_mono (Set.preimage_mono h)
  indep dj := D.region_indep (dj.preimage rail)

variable {D} {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}
  {u v : W.C.Back.Arr}

theorem Loc.see_region (he : D.Loc s A e) (sub : (s : Set α) ⊆ S) (x) :
    D.see e x ∈ D.region S := by
  obtain ⟨y, hy⟩ := he.see_mem x
  rw [← hy]
  exact D.in_region sub _

theorem Loc.send_on (he : D.Loc s A e) (sub : (s : Set α) ⊆ S)
    {f : W.G.Back.NFlag} (hf : f.host = W.H A) :
    D.On S (D.send e f) := by
  intro t
  rw [he.cut_send hf]
  exact he.see_region sub _

theorem Loc.block_on (he : D.Loc s A e) {rail : α → ℕ} {U : Set ℕ}
    (sub : (s : Set α) ⊆ rail ⁻¹' U) {f : W.G.Back.NFlag} (hf : f.host = W.H A) :
    (D.block rail).On U (D.send e f) := he.send_on sub hf

variable {x : F M}

theorem Flip.on {τ} (F : D.Flip τ) (m : Set.MapsTo τ S T) (h : D.On S x) :
    D.On T (pushF F.act x) := by
  intro t
  rw [F.act.embed.toPush.cut_pushF]
  refine D.region_ind (p := fun z => F.act z ∈ D.region T)
    ((D.region T).isClosed.preimage F.act.embed.toPush.continuous) ?_ (h t)
  intro s sub z
  have he := D.loc_std s
  rw [← paint_val, ← D.see_std z.le, F.carries he _ z.le]
  exact (F.loc he).see_region (by
    rw [Finset.coe_image]
    rintro _ ⟨i, hi, rfl⟩
    exact m (sub hi)) _

namespace Loc

variable {e' : Chart W α} (he : D.Loc s A e) (he' : D.Loc s A e')
include he he'

theorem spin_on (sub : (s : Set α) ⊆ S) (h : D.On S x) :
    D.On S (pushF (D.spin e e') x) := by
  intro t
  rw [(D.spin e e').embed.toPush.cut_pushF]
  refine D.region_ind (p := fun z => D.spin e e' z ∈ D.region S)
    ((D.region S).isClosed.preimage (D.spin e e').embed.toPush.continuous) ?_ (h t)
  intro t ht z
  have hd := D.loc_std (s ∪ t)
  have l : s ⊆ s ∪ t := Finset.subset_union_left
  have r : t ⊆ s ∪ t := Finset.subset_union_right
  rw [← D.hor.up r]
  obtain ⟨y, hy⟩ := hd.onto (D.dir.up _ (s ∪ t) z)
  rw [← hy, he.spin_rotate he' hd l _ y.le]
  exact (he.rotate_loc he' hd l).see_region
    (by rw [Finset.coe_union]; exact Set.union_subset sub ht) _

theorem spin_id (dj : Disjoint (s : Set α) S) (h : D.On S x) :
    pushF (D.spin e e') x = x := by
  refine cut_ext fun t => ?_
  rw [(D.spin e e').embed.toPush.cut_pushF]
  refine D.region_ind (p := fun z => D.spin e e' z = z)
    (isClosed_eq (D.spin e e').embed.toPush.continuous continuous_id) ?_ (h t)
  intro t ht z
  rw [← paint_val, ← D.see_std z.le]
  exact he.spin_fix he' (D.loc_std _) (Finset.disjoint_coe.mp (dj.mono_right ht)) _ z.le

end Loc
end OAI.NumberTheory.BSD.RADCOM.C14.Atlas
