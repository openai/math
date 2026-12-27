module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl

/-!
# Controls for branches
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

namespace Branch

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J : Type}

/-- Basic exponential-linear control. Assumes nothing on input or output;
combine with `Fits` and the input/output ribbon controls. -/
structure Ctrl (u : I → ℝ) (b : I → Branch) (X : I → Ribbon) : Prop where
  edge : Spoke.Ctrl u (fun i => (b i).edge)
  place : ExpLin u (fun i => (b i).place.size)
  inverse : ExpLin u (fun i => ((b i).gap (X i))⁻¹)

namespace Ctrl

theorem const (u : I → ℝ) {b : Branch} (X : Ribbon) (h : b.edge.Valid) :
    Ctrl u (fun _ => b) (fun _ => X) := ⟨.const u h,.const ..,.const ..⟩

variable {u : I → ℝ} {b : I → Branch} {X Y : I → Ribbon}

theorem comp (h : Ctrl u b X) (f : J → I) :
    Ctrl (fun j => u (f j)) (fun j => b (f j)) (fun j => X (f j)) :=
  ⟨h.edge.comp f,h.place.comp f,h.inverse.comp f⟩

theorem mono (h : Ctrl u b X) {v : I → ℝ} (hv : Lin v u) : Ctrl v b X :=
  ⟨h.edge.mono hv,h.place.mono hv,h.inverse.mono hv⟩

theorem reindex (h : Ctrl u b X) (f : J → I) {v : J → ℝ} (hv : Lin v (u ∘ f)) :
    Ctrl v (fun j => b (f j)) (fun j => X (f j)) :=
  (h.comp f).mono hv


theorem of_width (h : Ctrl u b X)
    (e : ∀ i, (X i).width (b i).leaf = (Y i).width (b i).leaf) :
    Ctrl u b Y :=
  ⟨h.edge,h.place,h.inverse.congr fun i => by simp [Branch.gap,e]⟩

theorem direct (hX : Ribbon.Geo u X) {x : I → ℝ} {v : I → Place ℚ}
    (hv : ExpLin u (fun i => (v i).size)) (hx : ∀ i, x i ∈ (X i).leaves)
    (hi : ExpLin u (fun i => (((X i).star.spoke (x i)).mass - (X i).width (x i))⁻¹)) :
    Ctrl u (fun i => Branch.direct (X i) (x i) (v i)) X :=
  ⟨hX.spoke hx,hv,hi⟩

theorem direct_of_gapped (hX : Ribbon.Geo u X) (g : Ribbon.Gapped u X)
    {x : I → ℝ} {v : I → Place ℚ}
    (hv : ExpLin u (fun i => (v i).size)) (hx : ∀ i, x i ∈ (X i).leaves) :
    Ctrl u (fun i => Branch.direct (X i) (x i) (v i)) X := by
  apply direct hX hv hx
  refine (g.comp (fun i => ⟨(i,x i),hx i⟩)).neg.congr ?_
  intro i
  rw [← inv_neg,neg_sub]

theorem gap (h : Ctrl u b X) (hX : Ribbon.Geo u X) :
    ExpLin u (fun i => (b i).gap (X i)) :=
  h.edge.mass.sub (hX.width _)

theorem pad (h : Ctrl u b X) (hX : Ribbon.Geo u X) :
    Controlled u (fun i => (b i).pad (X i)) :=
  h.edge.pad (h.gap hX) h.inverse

theorem lock (h : Ctrl u b X) (hX : Ribbon.Geo u X) (hY : Ribbon.Geo u Y) :
    ExpLin u (fun i => (b i).lock (X i) (Y i)) :=
  h.edge.lock (h.gap hX) h.inverse h.place (hY.width _).abs

theorem cost (h : Ctrl u b X) (hX : Ribbon.Geo u X) (hY : Ribbon.Geo u Y)
    (hf : ∀ i, (b i).Fits (X i) (Y i)) :
    ExpLin u (fun i => (b i).cost (X i) (Y i)) := by
  have hl := h.lock hX hY
  refine (hl.ite (fun i => (b i).hook = (Y i).star.root)
    ((hY.edge (fun i => (b i).hook)).price h.place hl)).congr fun i => ?_
  unfold Branch.cost
  split
  · rfl
  · rw [Ribbon.edge_of_mem _ ((Y i).mem_leaves.mpr ⟨(hf i).hook_mem,‹_›⟩)]

end Ctrl
end Branch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
