module

public import OAI.NumberTheory.BSD.C05.Grid.Raise.LexVal
public import OAI.NumberTheory.BSD.C05.Grid.Raise.CallData
public import OAI.NumberTheory.BSD.C05.Grid.Raise.Cols
public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete
public import OAI.NumberTheory.BSD.C05.Env.Ext
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Post
import OAI.NumberTheory.BSD.C05.Grid.Raise.Family
import OAI.NumberTheory.BSD.C05.Grid.Ultra.Const
import OAI.NumberTheory.BSD.C05.Grid.Ultra.Pi
import OAI.NumberTheory.BSD.C05.Grid.Raise.Ultra

/-!
# Joint realization of call data for the steps of a chain

Suppose we have an array in an environment A, of
* lane families on all faces, with regularity and given volumes;
* step families on all faces, with call data;
* a filtration of the sum of lanes, with the step diagrams;

all indexed by a stage parameter. Then in any environment extending A
by an ultralimit on these stages, we realize:
* lane families as before;
* regular step families on tiny faces, having exact step lengths given
  by calls;
* a test inequality comparing lane and step diagrams on tiny faces.

Proof: doubly raise the filtration, unchanged up to iso on the sum of
lanes, and take an ultralimit.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Raise

open ShaFiniteness Stage Filter Topology
open scoped Matrix

variable {M : MarkAlg} {A B : Env} {J : Type} {u : Ultrafilter J}
  {κ : Bool → Type} {I : Type} [Finite I] {n : ℕ}

@[expose] public section Families

variable {b α β : Type} [Finite b] [Finite α] [Finite β]

/-- Numerical data used to prescribe lengths. -/
structure Profile (κ : Bool → Type) (b α β I : Type) (n : ℕ) where
  Z : DCols κ (DPair α β)
  lane : I → (t : Tier) → DFace (t.axes b α β) → DWidth (t.axes b α β) → ℝ
  mass : Fin n → ℝ
  call : Fin n → ∀ c, (κ c → ℝ) → ℝ → ℝ

section

variable (M A) (Y : Pad b A.C)

/-- Input. -/
structure Cohort (u : Ultrafilter J) (p : Profile κ b α β I n) where
  lane : I → J → FFam M α β Y
  lane_reg (i j t) : ((lane i j).tier t).Reg A.scalars
  lane_vol (i j t f W) : (((lane i j).tier t).cell f W).vol = p.lane i t f.val W
  step : Fin n → J → FFam M α β Y
  step_data (k) (t : Tier) [∀ c, Fintype (t.axes b α β c)] :
    Rep.CallData A.scalars (fun j => (step k j).tier t) u
      (p.mass k) (p.Z.pad (t.left b α β)) (p.call k)
  filtered (j t) :
    (Rep.pi (fun i => (lane i j).tier t)).LexFiltered (fun k => (step k j).tier t)

/-- Output. Test inequality via `LexVal.filtered_pi`. -/
structure Realization (p : Profile κ b α β I n) where
  lane : I → FFam M α β Y
  lane_reg (i t) : ((lane i).tier t).Reg A.scalars
  lane_vol (i t f W) : (((lane i).tier t).cell f W).vol = p.lane i t f.val W
  step : Fin n → GFam M α β Y
  step_reg (k t) : ((step k).tier t).Reg A.scalars
  step_point (k t f) (hf : f.val.Point) (W) :
    (((step k).tier t).cell f W).vol = f.val.b * p.mass k
  step_curve (k) (t : Tier) [∀ c, Fintype (t.axes b α β c)]
      (f) {c x} (hf : f.val.Direction c x) (W) :
    (((step k).tier t).cell f W).vol =
      f.val.b * p.call k c ((p.Z.pad (t.left b α β) c) *ᵥ x) ((W c).quad x)
  filtered (t) :
    (Rep.pi (fun i => ((lane i).tier t).tiny)).LexFiltered (fun k => (step k).tier t)

end
end Families

private def Admissible {Q : Shape} (e : A.Ext B u) (X : J → Rep Q A.C) : Prop :=
  ∀ i, e.P.adm (fun j => (X j).obj i)

section SingleTier

variable {ι : Bool → Type}

section

variable [∀ c, Finite (ι c)] {e : A.Ext B u}
  {D : I → J → FDiag M ι A.C} {X : Fin n → J → FDiag M ι A.C}
  {d : I → FDiag M ι B.C} {x : Fin n → GDiag M ι B.C}
  {s : J → Bool → Brush M ι}

private lemma filtered
    (l : ∀ i, Rep.Link e.P (D i) (d i))
    (m : ∀ k, Rep.Link e.P (fun j => ((X k j).raiseBoth (s j)).tiny) (x k))
    (hD : ∀ i j, (D i j).Pencils)
    (h : ∀ j, (Rep.pi (fun i => D i j)).LexFiltered (fun k => X k j)) :
    (Rep.pi (fun i => (d i).tiny)).LexFiltered x := by
  let p := FShape.incl M (fun f : DFace ι => fun _ : f.Tiny => True.intro)
  refine ((Rep.Link.pi l).pre p).lexFiltered m fun j => ?_
  exact (((h j).raiseBoth (s j)).of_iso
    ((Rep.Pencils.pi (fun i => hD i j)).raiseBothIso _).symm).pre p

end

section
variable [∀ c, Finite (ι c)] {C : Stage} (D : FDiag M ι C)

private lemma tiny_obj (z) :
    D.tiny.obj z = D.cell ⟨z.face.val, trivial⟩ z.width := rfl

private lemma tiny_limit {e : A.Ext B u} {X : J → FDiag M ι A.C}
    {x : GDiag M ι B.C}
    (l : Rep.Link e.P (fun j => (X j).tiny) x)
    (f W) :
    Tendsto (fun j => ((X j).cell ⟨f.val, trivial⟩ W).vol) u
      (𝓝 (x.cell f W).vol) :=
  e.tendsto_vol (l.cell f W)

end

variable [∀ c, Fintype (ι c)] (e : A.Ext B u)
  {X : J → FDiag M ι A.C} {r : ℝ} {Z : DCols κ ι} {H : ∀ c, (κ c → ℝ) → ℝ → ℝ}
  (h : Rep.CallData A.scalars X u r Z H)
  {s : J → Bool → Brush M ι} (hs : Brush.Growth s u Z)

include h hs

private lemma adm : Admissible e (fun j => ((X j).raiseBoth (s j)).tiny) := by
  intro z
  simp only [tiny_obj]
  obtain ⟨v, hv⟩ := h.convergent_raiseBoth hs ⟨z.face.val, trivial⟩ z.face.2 z.width
  obtain ⟨w, hw⟩ := exists_gt v
  refine e.ultra.adm ⟨w, (hv.eventually_lt_const hw).mono fun j hj => ?_⟩
  rw [Pi.one_apply, one_mul]
  exact hj.le

variable {e} {x : GDiag M ι B.C}
  (l : Rep.Link e.P (fun j => ((X j).raiseBoth (s j)).tiny) x)
include l

private lemma step_reg : x.Reg B.scalars := by
  refine l.reg_of_ldefect (K := fun _ => A.scalars) e.rel_scalar e.ultra.toLimit
    (fun j => ((h.rels j).raiseBoth _).restrictFaces _) fun τ => ?_
  simp only [Rep.tiny, PTest.row_restrictFaces]
  apply h.ldefect_raiseBoth hs
  rw [PTest.base_incl]
  exact τ.base.2

omit hs in
private lemma step_point (f) (hf : f.val.Point) (W) :
    (x.cell f W).vol = f.val.b * r :=
  tendsto_nhds_unique (tiny_limit l f W)
    (tendsto_const_nhds.congr (fun j =>
      (h.point_raiseBoth j _ ⟨f.val, trivial⟩ hf W).symm))

private lemma step_curve (f) {c v} (hf : f.val.Direction c v) (W) :
    (x.cell f W).vol = f.val.b * H c ((Z c) *ᵥ v) ((W c).quad v) :=
  tendsto_nhds_unique (tiny_limit l f W)
    (h.curve_raiseBoth hs ⟨f.val, trivial⟩ hf W)

end SingleTier

private lemma liftFamily {Λ : PadShape} {F : FamShape Λ} {Y : Padding Λ A.C}
    (e : A.Ext B u)
    (D : (t : Tier) → J → Rep (F.shape t) A.C) (X : J → Family F Y)
    (h : ∀ t j, (X j).tier t = D t j)
    (ha : ∀ t, Admissible e (D t)) :
    ∃ x : Family F (Y.post e.F), Nonempty (∀ t, Rep.Link e.P (D t) (x.tier t)) := by
  obtain rfl : D = fun t j => (X j).tier t := (funext fun t => funext (h t)).symm
  obtain ⟨x, ⟨l⟩⟩ := Family.exists_link (Y.constLink e) (X := X) ha
  exact ⟨x, ⟨l.tier⟩⟩

variable {b α β : Type} [Finite b] [Finite α] [Finite β]
  {p : Profile κ b α β I n} {Y : Pad b A.C}
  (D : Cohort M A Y u p)

private lemma adm_lane (e : A.Ext B u) (i t z) :
    e.P.adm (fun j => ((D.lane i j).tier t).obj z) :=
  e.ultra.adm ⟨p.lane i t z.face.val z.width, Eventually.of_forall fun j => by
    rw [Pi.one_apply, one_mul]
    exact (D.lane_vol i j t z.face z.width).le⟩

private lemma realize' (e : A.Ext B u)
    (s : (t : Tier) → J → Bool → Brush M (t.axes b α β))
    (hs : ∀ (t : Tier) [∀ c, Fintype (t.axes b α β c)],
      Brush.Growth (s t) u (p.Z.pad (t.left b α β)))
    (X : Fin n → J → GFam M α β Y)
    (h : ∀ k t j, (X k j).tier t = (((D.step k j).tier t).raiseBoth (s t j)).tiny) :
    Nonempty (Realization M B (Y.post e.F) p) := by
  choose d ld using fun i => liftFamily e _ (D.lane i) (fun _ _ => rfl) (adm_lane D e i)
  choose x lx using fun k => liftFamily e _ (X k) (h k) (fun t =>
    letI : ∀ c, Fintype (t.axes b α β c) := fun _ => Fintype.ofFinite _
    adm e (D.step_data k t) (hs t))
  exact ⟨{
    lane := d
    lane_reg i t := ((ld i).some t).reg (K := fun _ => A.scalars) e.rel_scalar
      (fun j => D.lane_reg ..)
    lane_vol i t f W := tendsto_nhds_unique (e.tendsto_vol (((ld i).some t).cell f W))
      (tendsto_const_nhds.congr (fun j => (D.lane_vol i j t f W).symm))
    step := x
    step_reg k t :=
      letI : ∀ c, Fintype (t.axes b α β c) := fun _ => Fintype.ofFinite _
      step_reg (D.step_data k t) (hs t) ((lx k).some t)
    step_point k t :=
      letI : ∀ c, Fintype (t.axes b α β c) := fun _ => Fintype.ofFinite _
      step_point (D.step_data k t) ((lx k).some t)
    step_curve k t _ := step_curve (D.step_data k t) (hs t) ((lx k).some t)
    filtered t := filtered (fun i => (ld i).some t) (fun k => (lx k).some t)
      (fun i j => (D.lane_reg i j t).pencil) (fun j => D.filtered j t)
  }⟩

include D

/-- Realize given a stage index parameter tending to infinity. No growth rate needed. -/
public theorem Cohort.realize (e : A.Ext B u) [Nonempty α] [Nonempty β]
    {r : J → ℕ} (hr : Tendsto r u atTop) :
    Nonempty (Realization M B (Y.post e.F) p) := by
  let : ∀ c, Fintype (DPair α β c) := fun _ => Fintype.ofFinite _
  let : ∀ c, Nonempty (DPair α β c)
    | false => ‹Nonempty α›
    | true => ‹Nonempty β›
  obtain ⟨s, hs⟩ := Brush.exists_growth M hr p.Z
  refine realize' D e (fun t j c => (s j c).pad (t.left b α β)) (fun t _ => hs.pad _)
    (fun k j => ((D.step k j).raiseBoth (s j)).tiny) ?_
  exact fun k t j => congrArg Rep.tiny ((D.step k j).raiseBoth_tier (s j) t)

end OAI.NumberTheory.BSD.C05.Raise
