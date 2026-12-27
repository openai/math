module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Stability
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Monitor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.UL
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Intervals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.ClonePack

/-!
# At one index: cylinder and restrict

Given an acceptable secondary, realize its full body at the lens
zoom; implement the change of rank by tensoring with a neutral,
taking cylinders of cuts. Take a quotient bundle to restrict to
the lens piece.

`Lens.Console`: information to carry onward to the limit.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.H.Restrict.Lens
open P2 P2.H SharedCat

variable {Y : Type} [CompleteLattice Y] (l : Lens Y)

variable [MetricSpace Y] [LengthLattice Y]
  {F : Level} (B : Body Y (shares F))

structure Console where
  A : Arith.{0}
  depth : Pole → Depth A
  qualities : Qualities A
  field : Mat.Data depth F
  Q : A.C
  bundle : Bundle Q
  mass_eq : mass Q = l.rank
  cast : l.Piece → Cut Q → Prop
  clone : ∃ d : Clone.Desk (Gauss.TensorCat.of A.G),
    d.Covers (A.η.obj Q) (fun V => ∃ x, cast x V)
  empty : cast ⊥ ⊤
  full : cast ⊤ ⊥
  sup {x y U V} : cast x U → cast y V → cast (x ⊔ y) (U ⊓ V)
  inf {x y U V} : cast x U → cast y V → cast (x ⊓ y) (U ⊔ V)
  codim {x U} : cast x U → mass Q - size U = l.w * size x
  sells {x : l.Piece} {c : ℝ}
    (h : B.cost x ≤ ((c * l.Δ : ℝ) : WithTop ℝ)) :
    ∃ U, cast x U ∧ Rational U ∧ -cutDeg U ≤ l.w * c
  gap {k a b K U V} (hk : cast k K) (ha : cast a U) (hb : cast b V)
    {s} (hs : Sector.Here s F) {t : ℝ} (ht : 0 ≤ t) :
    (depth (t • s.pole)).miss K U V = l.w * (
      B.miss (s.district F) (t * l.Δ) k a b / l.Δ)
  h1 : H1 Q 0 = 0

section Cylinder
variable {l B}
  (g : B.Glass l.Δ)
  (W : g.A.C)

def Shows (x : Y) (U : Cut (g.T ⊗ W)) : Prop :=
  ∃ f : Cut g.T, g.cast x f ∧ f ⊗ₖ ⊤ = U

namespace Shows

private lemma empty : Shows g W ⊥ ⊤ :=
  ⟨_, g.empty, by simp⟩

variable {g W}
variable {x y : Y} {U V : Cut (g.T ⊗ W)}

private lemma sup (h : Shows g W x U) (h' : Shows g W y V) :
    Shows g W (x ⊔ y) (U ⊓ V) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨f',hf',rfl⟩ := h'
  refine ⟨f ⊓ f', ?_, inf_tensorCut ..⟩
  exact g.rank.inf (a := OrderDual.toDual x) (c := OrderDual.toDual y)
    hf hf'

private lemma inf (h : Shows g W x U) (h' : Shows g W y V) :
    Shows g W (x ⊓ y) (U ⊔ V) := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨f',hf',rfl⟩ := h'
  refine ⟨f ⊔ f', ?_, sup_tensorCut ..⟩
  exact g.rank.sup (a := OrderDual.toDual x) (c := OrderDual.toDual y)
    hf hf'

private lemma anti (h : Shows g W x U) (h' : Shows g W y V) (hle : x ≤ y) :
    V ≤ U := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨f',hf',rfl⟩ := h'
  exact tensorCut_mono ((g.rank.le_iff (a := OrderDual.toDual y) (c := OrderDual.toDual x)
      hf' hf).mp hle) le_rfl

private lemma rational (h : Shows g W x U) : Rational U := by
  obtain ⟨_,hf,rfl⟩ := h
  exact (g.rational hf).tensor (rational_top _)

variable (hw : mass W = l.w)
include hw

private lemma codim (h : Shows g W x U) :
    mass (g.T ⊗ W) - size U = l.w * size x := by
  obtain ⟨f,hf,rfl⟩ := h
  have h₁ := g.rank.size_eq (a := OrderDual.toDual x) hf
  have h₂ := g.rank.size_eq (a := OrderDual.toDual ⊥) g.empty
  rw [size_toDual,size_bot,sub_zero,size_top] at h₂
  change _ = mass g.T at h₂
  rw [size_tensorCut,size_top,mass_tensor]
  change _ - _ * mass W = _
  rw [hw, ← sub_mul, mul_comm, ← h₁, size_toDual,h₂, sub_sub_cancel]

variable [Neutral W]

private lemma sells (c : ℝ) (h : B.cost x ≤ ((c * l.Δ : ℝ) : WithTop ℝ)) :
    ∃ U, Shows g W x U ∧ -cutDeg U ≤ l.w * c := by
  obtain ⟨f,hf,hcost⟩ := g.sells h
  refine ⟨_,⟨_,hf,rfl⟩,?_⟩
  rw [(g.rational hf).cutDeg_tensor_top,deg_eq_zero,mul_zero,zero_add,
    hw,mul_comm,← mul_neg]
  exact mul_le_mul_of_nonneg_left hcost l.w_pos.le

private lemma gap {k K}
    (hk : Shows g W k K) (hu : Shows g W x U) (hv : Shows g W y V)
    {s} (hs : Sector.Here s F) {t : ℝ} (ht : 0 ≤ t) :
    (g.depth (t • s.pole)).miss K U V = l.w * (
      B.miss (s.district F) (t * l.Δ) k x y / l.Δ) := by
  obtain ⟨_,hk,rfl⟩ := hk
  obtain ⟨_,hu,rfl⟩ := hu
  obtain ⟨_,hv,rfl⟩ := hv
  rw [Depth.miss_tensor_top _ _ (g.rational hk) (g.rational hu) (g.rational hv),
    hw,mul_comm,g.gap hk hu hv hs ht]

end Shows

private lemma clone :
    ∃ d : Clone.Desk (Gauss.TensorCat.of g.A.G),
      d.Covers (g.A.η.obj (g.T ⊗ W)) (fun V => ∃ x, Shows g W x V) := by
  obtain ⟨d,h⟩ := g.clone
  obtain ⟨_,k⟩ := h.cylinders W
  refine ⟨_,k.sub ?_⟩
  rintro _ ⟨x,f,hf,rfl⟩
  exact ⟨f, ⟨x,hf⟩,rfl⟩

end Cylinder

section Quotient

variable {A : Arith.{0}} {X Y' : A.C}

private lemma lower (π : X ⟶ Y') [Epi π] (U : Cut Y') (h : Rational (pullCut π U)) :
    Rational U := by
  simpa [pushCut_pullCut,pushCut_top_of_epi] using h.push π

private lemma colower (π : X ⟶ Y') [Epi π] (U : Cut Y') :
    mass Y' - size U = mass X - size (pullCut π U) := by
  have h := size_pullCut π ⊤
  rw [pullCut_top,pushCut_top_of_epi,top_inf_eq,size_top,size_top] at h
  change mass X = mass Y' + _ at h
  rw [size_pullCut,pushCut_top_of_epi,top_inf_eq,h,add_sub_add_right_eq_sub]

private lemma peel [Neutral X] {U : Cut X} (h : Rational U) :
    ∃ (Q : A.C) (π : X ⟶ Q), Bundle Q ∧ Epi π ∧ pullCut π ⊥ = U ∧
      H0 Q 0 = -cutDeg U ∧ H1 Q 0 = 0 := by
  have h1 : H1 (sat U).quot 0 = 0 := le_antisymm
    ((H1_quot_le _ _).trans (H1_neutral _ le_rfl).le) (H1_nonneg ..)
  refine ⟨_, (sat U).proj, inferInstance, inferInstance, ?_, ?_, h1⟩
  · rw [pullCut_proj_bot,h.liftCut_sat]
  · have h0 := H0_sub_H1 (sat U).quot 0
    simpa only [h1, sub_zero,chi,mul_zero,zero_mul,add_zero,deg_quot,deg_eq_zero,
      zero_sub] using! h0

end Quotient

/-- Restrict the tensor bundle to the requested cut. H¹ at zero
vanishes as this is a quotient of a neutral bundle. H⁰ at zero
is bounded in terms of the *restriction cost*. -/
theorem exists_console (h : B.Acceptable) (c : ℝ)
    (hc : B.cost l.C ≤ ((c * l.Δ : ℝ) : WithTop ℝ)) :
    ∃ C : l.Console B, H0 C.Q 0 ≤ l.w * c := by
  obtain ⟨g⟩ := h _ l.Δ_pos
  obtain ⟨W,hn,hw⟩ := g.qualities.neutral l.w_pos.le
  obtain ⟨U, hU, hcost⟩ := Shows.sells hw c hc
  obtain ⟨Q,π,b,e,ker,h0,h1⟩ := peel hU.rational
  let cast (x : l.Piece) (V : Cut Q) := Shows g W x (pullCut π V)
  have rat (x V) (h : cast x V) := lower π V (Shows.rational h)
  refine ⟨{
    A := _
    depth := g.depth
    qualities := g.qualities
    field := g.field
    Q := Q
    bundle := b
    mass_eq := ?_
    cast := cast
    clone := by
      obtain ⟨_,h⟩ := clone g W
      rw [pullCut,Subobject.pull_bot] at ker
      refine ⟨_,(h.epi (g.A.η.map π) (ker.symm ▸ ⟨_,hU⟩)).sub ?_⟩
      rintro V ⟨x,hx⟩
      refine ⟨pullCut π V, ⟨_,hx⟩, ?_⟩
      change _ = pushCut _ _
      rw [pushCut_pullCut,pushCut_top_of_epi,top_inf_eq]
    empty := ?_
    full := ?_
    sup := ?_
    inf := ?_
    codim := ?_
    sells := ?_
    gap := ?_
    h1 := h1
  }, h0.trans_le hcost⟩
  · have h := colower π ⊥
    rw [ker,size_bot,sub_zero] at h
    exact h.trans (Shows.codim hw hU)
  · unfold cast
    rw [pullCut_top]
    exact Shows.empty ..
  · unfold cast
    rw [ker]
    exact hU
  · intros x y V Z hx hy
    unfold cast
    rw [pullCut_inf]
    exact Shows.sup hx hy
  · intros x y V Z hx hy
    unfold cast
    rw [pullCut_sup]
    exact Shows.inf hx hy
  · intro x V hx
    exact (colower π V).trans (Shows.codim hw hx)
  · intro x d hx
    obtain ⟨V,hV,hc'⟩ := Shows.sells (x := x.val) hw d hx
    have hle := hV.anti hU x.2
    refine ⟨_, ?_, hV.rational.push π, (neg_le_neg (hV.rational.cutDeg_le_push π)).trans hc'⟩
    unfold cast
    rwa [pullCut_pushCut,ker,sup_eq_right.mpr hle]
  · intro k a r K V Z hk ha hr s hs t ht
    rw [← Depth.miss_pull _ π (rat _ _ hk) (rat _ _ ha) (rat _ _ hr)]
    exact Shows.gap hw hk ha hr hs ht

end BSD.H.Restrict.Lens

end

/-!
# The monitor at the ultralimit

From a sequence of acceptable secondary bodies over a cofinal run
of levels, and a microscope with controlled cost, construct
an arithmetic realization of the limit cuts.
-/

@[expose] public noncomputable section
open _root_.Filter Filter Topology

namespace BSD.H.Restrict.Microscope
open P2 P2.H SharedCat
open Bundles.ALimit

variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)]

variable {u : Ultrafilter ℕ} {p : Plate u}
variable [∀ n, MetricSpace (Y n)] [∀ n, LengthLattice (Y n)]
  {F : ℕ → Level}
  (B : ∀ n, Body (Y n) (shares (F n)))

structure House (M : Microscope Y p) where
  C (n) : (M.row n).Console (B (p.n n))
  rank : ∃ W, Tendsto (fun n => (M.row n).rank) ↑p.v (𝓝 W)
  h0 : Tendsto (fun n => H0 (C n).Q 0) ↑p.v (𝓝 0)
  cofinal : Tendsto (fun i => F (p.n i)) ↑p.v atTop

variable {M : Microscope Y p}

private theorem open_house (hb : ∀ n, (B n).Acceptable)
    (hf : Tendsto F ↑u atTop)
    {W} (hr : Tendsto (fun n => (M.row n).rank) ↑p.v (𝓝 W))
    (hp : M.priced B ⊤ 0) :
    Nonempty (M.House B) := by
  obtain ⟨c,hc,ht⟩ := hp
  choose C h0 using fun n => (M.row n).exists_console (B _) (hb _) (c n) (hc n)
  refine ⟨C, ⟨_,hr⟩, tendsto_order.2 ⟨?_,?_⟩, hf.comp p.tendsto⟩
  · exact fun _ h => .of_forall (fun n => h.trans_le (H0_nonneg ..))
  · exact fun d h => (ht d h).mono fun n hn => (h0 n).trans_lt hn

variable {B}
namespace House
variable (H : M.House B)

abbrev A (n) := (H.C n).A

instance frame (n) : FrameCompat (H.A n) := (H.C n).qualities.frame

lemma h1 : Tendsto (fun n => H1 (H.C n).Q 0) ↑p.v (𝓝 0) :=
  tendsto_const_nhds.congr (fun n => (H.C n).h1.symm)

@[instance_reducible] def seat : Fam H.A p.v where
  rep n := (H.C n).Q
  bundle n := (H.C n).bundle
  bound := by
    obtain ⟨W,h⟩ := H.rank
    obtain ⟨b,hb⟩ := exists_gt W
    exact ⟨b, (h.eventually (ge_mem_nhds hb)).mono fun n hn => (H.C n).mass_eq.trans_le hn⟩
  h0 := .of_zero 0 H.h0
  h1 := .of_zero 0 H.h1

variable [CountablyIncomplete p.v] (r : Receipt H.A p.v)

abbrev target := r.F.obj H.seat

variable (R : M.Film)

def Works (y : R.T) (K : Cut (H.target r)) : Prop :=
  ∃ x, R.q x = y ∧ ∃ k, (∀ n, (H.C n).cast (x n) (k n)) ∧
    r.cut H.seat k = K

private lemma codim (x : M.Cuts) (k) (h : ∀ n, (H.C n).cast (x n) (k n)) :
    mass (H.target r) - size (r.cut H.seat k) = size (R.q x) :=
  tendsto_nhds_unique ((r.tendsto_mass H.seat).sub (r.tendsto_size H.seat k))
    ((R.size_limit x).congr (fun n => ((H.C n).codim (h n)).symm))

private lemma works_room : RoomLink (fun y => H.Works r R (OrderDual.ofDual y)) := by
  have hmass := H.codim r R ⊤ (fun _ => ⊥) (fun n => (H.C n).full)
  rw [TopHomClass.map_top, r.cut_bot, size_bot, sub_zero] at hmass
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⊤, TopHomClass.map_top _, _, fun n => (H.C n).full, r.cut_bot _⟩
  · rintro a U b V ⟨x,hx,k,hk,rfl⟩ ⟨y,hy,l,hl,rfl⟩
    exact ⟨x ⊔ y, by rw [SupHomClass.map_sup,hx,hy]; rfl, _, fun n => (H.C n).sup (hk n) (hl n),
      r.cut_inf ..⟩
  · rintro a U b V ⟨x,hx,k,hk,rfl⟩ ⟨y,hy,l,hl,rfl⟩
    exact ⟨x ⊓ y, by rw [InfHomClass.map_inf,hx,hy]; rfl, _, fun n => (H.C n).inf (hk n) (hl n),
      r.cut_sup ..⟩
  · rintro a U ⟨x,hx,k,hk,rfl⟩
    rw [size_dual, ← hmass, ← hx, ← H.codim r R x k hk, sub_sub_cancel]

open Classical in
private def pick (y : R.T) := if h : ∃ K, H.Works r R y K then h.choose else ⊥

private lemma pick_eq {y K} (h : H.Works r R y K) : H.pick r R y = K := by
  have e : ∃ K, H.Works r R y K := ⟨_,h⟩
  rw [pick,_root_.dite_eq_left e]
  exact ((H.works_room r R).eq_iff (a := OrderDual.toDual y) (c := OrderDual.toDual y)
    e.choose_spec h).mp rfl

private lemma priced {x c} (h : M.priced B x c) :
    ∃ k, (∀ n, (H.C n).cast (x n) (k n)) ∧ r.Paid H.seat k ∧
      H.pick r R (R.q x) = r.cut H.seat k ∧
      -cutDeg (r.cut H.seat k) ≤ c := by
  obtain ⟨b,hb,ht⟩ := h
  choose k hk kr kc using fun n =>
    (H.C n).sells (x := x n) (hb n)
  have pay (d) (hd : c < d) :=
    r.le_cut H.seat k (tendsto_const_nhds (x := -d)) ((ht d hd).mono fun n hn =>
      ⟨kr n, neg_le.mp ((kc n).trans hn.le)⟩)
  exact ⟨k,hk,⟨.of_forall kr,(pay _ (lt_add_one _)).1⟩,
    H.pick_eq r R ⟨x,rfl,k,hk,rfl⟩, le_of_forall_gt_imp_ge_of_dense (fun d hd =>
      neg_le.mpr (pay d hd).2)⟩

omit [CountablyIncomplete p.v] in
lemma field (E : Level) : ∀ᶠ n in p.v, Mat.Data (H.C n).depth E :=
  (H.cofinal.eventually (eventually_ge_atTop E)).mono
    (fun n hn => (H.C n).field.restrict hn)

omit [CountablyIncomplete p.v] in
private lemma budget (s : Sector) {t : ℝ} (ht : 0 ≤ t) :
    CostBound p.v (fun n => (H.C n).depth (t • s.pole)) := by
  refine .of_tendsto (tendsto_const_nhds (x := (t • s.pole).width) |>.congr' ?_)
  refine (H.cofinal.eventually s.eventually_here).mono (fun n hn => ?_)
  refine ((H.C n).field.cost ((show Mat.Effective (F (p.n n)) s.pole from ?_).smul ht)).symm
  rw [hn.expand]
  exact Finset.sum_induction _ (Mat.Effective (F (p.n n))) (fun _ _ => Mat.Effective.add)
    .zero (fun _ _ => .place ..)

include H in
theorem monitor : Nonempty (R.Monitor B) := by
  obtain ⟨r⟩ := exists_receipt H.A p.v
  obtain ⟨sh,pro,dep⟩ := r.provider (fun n => (H.C n).qualities) _ H.field
  refine ⟨{
    A := _
    shifts := sh
    provider := pro
    T := H.target r
    neutral := r.neutral_of_tendsto H.seat H.h0 H.h1
    cast := H.Works r R
    clone := by
      choose d h using fun i => (H.C i).clone
      refine ⟨_,(Clone.Desk.ul_covers d p.v H.seat.gen (.of_forall h)).sub ?_⟩
      rintro _ ⟨_,x,rfl,k,hk,rfl⟩
      exact ⟨_,.of_forall (fun i => ⟨_,hk i⟩),rfl⟩
    pick := H.pick r R
    rank := H.works_room r R
    empty := ⟨⊥,map_bot _,_,fun n => (H.C n).empty,r.cut_top _⟩
    sells := ?_
    gap := ?_
  }⟩
  · intro x c hx
    obtain ⟨k,hk,kr,e,kc⟩ := H.priced r R hx
    rw [e]
    exact ⟨⟨_,rfl,k,hk,rfl⟩,kr.2,kc⟩
  · intro k a b ck ca cb hk ha hb s t ht
    obtain ⟨K,hK,pK,eK,-⟩ := H.priced r R hk
    obtain ⟨U,hU,pU,eU,-⟩ := H.priced r R ha
    obtain ⟨V,hV,pV,eV,-⟩ := H.priced r R hb
    rw [eK,eU,eV,sector_pole,posPart_eq_self.mpr ht]
    refine (Receipt.tendsto_miss pK pU pV (H.budget s ht) (dep _)).congr' ?_
    exact (H.cofinal.eventually s.eventually_here).mono
      (fun n hn => (H.C n).gap (hK n) (hU n) (hV n) hn ht)

end House

/-- Arithmetic realization of the receiver geometry and
UL local reduction gaps. No recovery hypothesis is needed yet. -/
theorem Film.exists_monitor (R : M.Film)
    (hb : ∀ n, (B n).Acceptable)
    (hf : Tendsto F ↑u atTop)
    (hp : M.priced B ⊤ 0) :
    Nonempty (R.Monitor B) := by
  have : CountablyIncomplete p.v := ⟨_,p.tendsto.mono_right R.cofinal⟩
  obtain ⟨H⟩ := open_house B hb hf R.mass hp
  exact H.monitor R

end BSD.H.Restrict.Microscope

end
end OAI.NumberTheory.BirchSwinnertonDyer
