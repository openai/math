module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Pier
public import OAI.NumberTheory.Langlands.BlochKato.Section.Flame
public import OAI.NumberTheory.Langlands.BinStep
import OAI.NumberTheory.Langlands.BlochKato.Section.Crisp
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Stage price

A concrete board, indexed by a disjoint family of slot pieces,
together with all remote points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam ArithmeticIntersections.Packet Descent Trace _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}
variable {ι : Type} [Fintype ι]

namespace Descent

structure Tray (d : ι → B.D) : Prop where
  slot (i) : B.Slot (d i)
  sep : Pairwise (fun i j => Separate (d i) (d j))

abbrev Bank (B : Surface G) := Bool × B.Bad
abbrev Money (F : Fam B.D) := (p : Bank B) → (F.farScope p.1 p.2).Room
abbrev Mint (F : Fam B.D) := Bank B → F.Model

def Fine {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (x : ι → Score2 L) : Prop := ∀ i, (x i).FiniteStep

def Coin (m : Mint F) : Prop := ∀ p, (m p).Far p.1 p.2

def cash (m : Mint F) : Money F := fun p => (F.farScope p.1 p.2).pt (m p)

def Rich (z : Money F) : Prop := z ∈ closure (cash '' {m | Coin m})

lemma Coin.rich {m : Mint F} (h : Coin m) : Rich (cash m) := subset_closure ⟨m,h,rfl⟩

lemma Rich.approx {z : Money F} [Finite B.Bad] (h : Rich z) :
    ∃ m : ℕ → Mint F, (∀ n, Coin (m n)) ∧ Tendsto (cash ∘ m) atTop (𝓝 z) := by
  obtain ⟨x,hx,h⟩ := mem_closure_iff_seq_limit.mp h
  choose m hm e using hx
  exact ⟨m,hm,by rwa [show cash ∘ m = x from funext e]⟩

lemma Coin.base [AxisAPI] [F.Sound] (A : F.Affine) : Coin (fun _ => F.free) :=
  fun _ => ⟨.refl _,A.free,F.ax.chi_free⟩

@[simp] lemma cash_free [OrdinaryAPI] [F.Sound] [Scope.RoomAPI] :
    cash (fun _ => F.free) = 0 := by
  ext p
  have h := (F.valid_axisScope (B.far_nonneg p.1 p.2) F.free (B.deg_far_pos p.1 p.2)).fm.pt_base 0
  change (F.farScope p.1 p.2).pt (twist _ _) = _ at h
  simp at h
  exact h

lemma Rich.zero [AxisAPI] [OrdinaryAPI] [F.Sound] [Scope.RoomAPI] (A : F.Affine) :
    Rich (0 : Money F) := cash_free (F:=F) ▸ (Coin.base A).rich

end Descent

namespace Cart

variable [Scene F] [Gates F] (C : Cart F)

structure Meter : Prop where
  affine : F.Affine
  std : External.Standard C.Ext

def board (d : ι → B.D) : Board F.Model (ι ⊕ Bank B) :=
  ⟨Sum.elim (fun i => hearth C.ext (d i)) (fun p => pier F p.1 p.2)⟩

def point (d : ι → B.D) (x : ι → Score2 C.Ext) (z : Money F) : (C.board d).Pt :=
  fun j => Sum.rec x z j

def chips (d : ι → B.D) (x : ι → Score2 C.Ext) (m : Mint F) :=
  Sum.elim (fun i => C.ext.flame C.exact (d i) (x i)) m

variable [Fintype B.Bad]

def bill (d : ι → B.D) (x : ι → Score2 C.Ext) (m : Mint F) : F.Model :=
  (C.board d).raw F.free (C.chips d x m)

def price (d : ι → B.D) (x : ι → Score2 C.Ext) (z : Money F) : ℝ :=
  (C.board d).pay F.free χ (C.point d x z)

namespace Meter

variable {C} {d : ι → B.D}

lemma split (C : Cart F) (t : Tray d) : Split Finset.univ (C.board d).d where
  nonneg
  | .inl i, _ => (t.slot i).nonneg
  | .inr p, _ => B.far_nonneg p.1 p.2
  apart := by
    rintro (i | p) _ (j | q) _ ne
    · exact t.sep (ne ∘ congrArg Sum.inl)
    · exact (t.slot i).separate_far q.1 q.2
    · exact ((t.slot j).separate_far p.1 p.2).symm
    · exact B.separate_far (ne ∘ congrArg Sum.inr)

variable [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
variable (A : C.Meter)
include A

lemma law (t : Tray d) :
    (C.board d).Law Model.Admissible F.free χ where
  split := split C t
  loc
  | .inl i => hearth_law A.affine (C.ext.crisp A.std A.affine) (t.slot i).nonneg
  | .inr p => pier_law A.affine p.1 p.2
  euler := A.affine.euler
  base := A.affine.free

variable (t : Tray d)
include t
variable {x : ι → Score2 C.Ext} {m : Mint F} {z : Money F}

omit [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Fintype B.Bad] [Fintype ι] in
lemma hit (fx : Fine x) (hm : Coin m) :
    (C.board d).Hit (C.point d x (cash m)) (C.chips d x m)
  | .inl i => ⟨fx i,C.ext.flame_glow C.exact A.std (t.slot i).nonneg (fx i).bounded⟩
  | .inr p => ⟨hm p,rfl⟩

lemma adm (fx : Fine x) (hm : Coin m) : (C.bill d x m).Admissible :=
  (A.law t).adm_raw (A.hit t fx hm)

lemma paste (fx : Fine x) (hm : Coin m) :
    Paste F.free Finset.univ (C.board d).d (C.chips d x m) (C.bill d x m) :=
  (A.law t).paste (A.hit t fx hm)

lemma pay (fx : Fine x) (hm : Coin m) :
    C.price d x (cash m) = χ (C.bill d x m) :=
  (A.law t).pay_hit (A.hit t fx hm)

variable {α : Type*} {l : Filter α} {u : α → ι → Score2 C.Ext}

omit t A [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  [Fintype B.Bad] [Fintype ι] in
lemma tendsto_point {y : α → Money F}
    (hx : Tendsto u l (𝓝 x)) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun a => C.point d (u a) (y a)) l (𝓝 (C.point d x z)) := by
  apply tendsto_pi_nhds.mpr
  rintro (i|p)
  · exact tendsto_pi_nhds.mp hx i
  · exact tendsto_pi_nhds.mp hy p

omit [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Fintype ι] in
lemma ready (x : ι → Score2 C.Ext) (hz : Rich z) :
    (C.board d).Ready (C.point d x z) := by
  obtain ⟨m,hm,h⟩ := hz.approx
  let y n i := (x i).binApprox n
  have hy : Tendsto y atTop (𝓝 x) := tendsto_pi_nhds.mpr (fun i => (x i).tendsto_binApprox)
  have fy (n) : Fine (y n) := fun _ => Score.finiteStep_binStep ..
  intro j
  apply mem_closure_of_tendsto (tendsto_pi_nhds.mp (tendsto_point hy h) j)
  exact .of_forall fun n => ⟨_,A.hit t (fy n) (hm n) j⟩

lemma tendsto {y : α → Money F} (hz : Rich z)
    (ry : ∀ᶠ a in l, Rich (y a)) (hx : Tendsto u l (𝓝 x)) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun a => C.price d (u a) (y a)) l (𝓝 (C.price d x z)) :=
  (A.law t).tendsto_pay (A.ready t x hz) (ry.mono fun _ r => A.ready t _ r) (tendsto_point hx hy)

lemma limit {y : α → Mint F} (hz : Rich z)
    (h : ∀ᶠ a in l, Fine (u a) ∧ Coin (y a)) (hx : Tendsto u l (𝓝 x))
    (hy : Tendsto (fun a => cash (y a)) l (𝓝 z)) :
    Tendsto (fun a => χ (C.bill d (u a) (y a))) l (𝓝 (C.price d x z)) :=
  (A.tendsto t hz (h.mono fun _ r => r.2.rich) hx hy).congr'
    (h.mono fun _ r => A.pay t r.1 r.2)

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
