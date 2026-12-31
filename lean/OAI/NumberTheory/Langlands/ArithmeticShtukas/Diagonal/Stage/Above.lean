module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Dial
import OAI.NumberTheory.Langlands.SplitExact
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Algebra of horizontal rows and graph lift
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}
    [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}] {k : Sky s G H}

namespace Above
variable {X Y Z : s.D.N} {f : s.D.W.Mat X Y}

local notation "Laws" => k.floor.Laws H.stored

theorem wire (h : Laws) (u : Mor X Y) : Above k (s.D.W.wire.map u) :=
  ⟨_,h.wire u⟩

theorem ident (h : Laws) (X : s.D.N) : Above k (aid (s.D.W.wire X)) := by
  rw [← s.D.W.wire.map_aid]
  exact wire h _

theorem seq (hf : Above k f) {g : s.D.W.Mat Y Z} (h : Laws) (hg : Above k g) :
    Above k (f ≫ₐ g) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  exact ⟨_,h.seq _ _ _ a b⟩

theorem add (hf : Above k f) {g} (h : Laws) (hg : Above k g) :
    Above k (f + g) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  exact ⟨_,h.add _ _ a b⟩

theorem wr (hf : Above k f) (h : Laws) (Z : s.D.N) :
    Above k (s.D.R.active.wr f Z) := by
  obtain ⟨a,rfl⟩ := hf
  exact ⟨_,h.whisker _ _ a Z⟩

theorem wl (hf : Above k f) (h : Laws) (Z : s.D.N) :
    Above k (s.D.R.active.wl Z f) :=
  (wire h _).seq h ((hf.wr h _).seq h (wire h _))

theorem neg (hf : Above k f) (h : Laws) : Above k (-f) := by
  simpa using hf.seq h (wire h (-aid _))

theorem sub (hf : Above k f) {g} (h : Laws) (hg : Above k g) : Above k (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add h (hg.neg h)

theorem move (hf : Above k f) (h : Laws) (m : s.D.S.Move) :
    Above k (s.D.R.stored.move m f) := by
  obtain ⟨m,rfl⟩ := s.U.cls_surjective (X := fun _ => S.Move) m
  obtain ⟨a,rfl⟩ := hf
  exact ⟨_,h.move _ _ a m⟩

theorem zero (hf : Above k f) (h : Laws) (ht : 0 < t)
    (he : s.D.W.coeff f t = 0) : f = 0 := by
  obtain ⟨a,rfl⟩ := hf
  have hh := h.rk _ _ a t
  rw [Wires.crk, he, Length.rk_zero, max_eq_left ht.le] at hh
  apply s.D.W.coeff_ext
  intro d
  rw [Wires.coeff_zero]
  apply Measured.faithful.rk_eq_zero.mp
  refine tendsto_nhds_unique (h.rk _ _ a d) ?_
  have h' := hh.const_mul (max d 0 / t)
  simpa only [←mul_assoc, div_mul_cancel₀ _ ht.ne', mul_zero] using h'

theorem reflect (hf : Above k f) {g} (hg : Above k g) (h : Laws) (ht : 0 < t)
    (he : s.D.W.coeff f t = s.D.W.coeff g t) : f = g := by
  apply sub_eq_zero.mp
  exact (hf.sub h hg).zero h ht (by rw [Wires.coeff_sub, he, sub_self])

theorem quiet_graph {U V : K} (F : AF K s.D.N)
    {g : s.D.W.Mat (F U) (F V)} (hg : Above k g)
    (h : Laws) (ht : 0 < t) {r}
    (hq : s.D.R.SupportsSb r
      ((F.seq (s.D.W.eval t)).graphSb (s.D.W.coeff g t))) :
    s.D.R.stored.Supports r g := by
  have e (m : s.D.S.Move) :
      s.D.R.moveSb m ((F.seq (s.D.W.eval t)).graphSb (s.D.W.coeff g t)) =
        (F.seq (s.D.W.eval t)).graphSb (s.D.W.coeff (s.D.R.stored.move m g) t) := by
    rw [AF.graphSb_as_ker, AF.graphSb_as_ker,s.D.R.moveSb_ker,
      s.D.R.coeff_move, Stored.move_sub, Stored.move_seq]
    simp
  intro m n he
  have hm := hq he
  rw [e,e,AF.graphSb_inj] at hm
  exact (hg.move h m).reflect (hg.move h n) h ht hm

variable [H.Sound]

omit [Serre.Available] [Brew] [Wires.ExtensionKit] in
private theorem back {U V : K} (a : H.arr U V) :
    ∃ b, a ≫ₐ b ≫ₐ a = a := by
  obtain ⟨s,hs⟩ := Stock.Sound.split a.range.proj a.range.short.epic
  obtain ⟨r,hr,-⟩ := a.range.short.left_of_right_split s hs
  obtain ⟨t,ht⟩ := Stock.Sound.split a.factor a.factor_epic
  have ht' : t ≫ₐ a = a.range.incl :=
    calc
      _ = t ≫ₐ a.factor ≫ₐ a.range.incl := by rw [Mor.factor_incl]
      _ = _ := by rw [← Mor.seq_assoc,ht,Mor.aid_seq]
  have hr' : a ≫ₐ r = a.factor :=
    calc
      _ = (a.factor ≫ₐ a.range.incl) ≫ₐ r := by rw [Mor.factor_incl]
      _ = _ := by rw [Mor.seq_assoc,hr,Mor.seq_aid]
  exact ⟨r ≫ₐ t,by rw [Mor.seq_assoc,ht', ← Mor.seq_assoc,hr',Mor.factor_incl]⟩

theorem cancel (hf : Above k f) (h : Laws) :
    ∃ g, Above k g ∧ f ≫ₐ g ≫ₐ f = f := by
  obtain ⟨a,rfl⟩ := hf
  choose b hb using fun i => back (a i)
  refine ⟨_,⟨b,rfl⟩,?_⟩
  rw [← h.seq, ← h.seq]
  exact congrArg (k.floor.hmat _ _) (funext hb)

open bip

theorem graph_lift {U V : K} (F : AF K s.D.N)
    {g : s.D.W.Mat X (F (bip U V))} (hg : Above k g)
    (h : Laws) (u)
    (hu : (s.D.W.coeff g t).range = (F.seq (s.D.W.eval t)).graphSb u) :
    ∃ v, Above k v ∧ s.D.W.coeff v t = u := by
  let A := F.seq (s.D.W.eval t)
  let p := g ≫ₐ s.D.W.wire.map (F.map fst)
  let q := g ≫ₐ s.D.W.wire.map (F.map snd)
  have ep : s.D.W.coeff p t = s.D.W.coeff g t ≫ₐ A.map fst := by
    rw [show p = _ ≫ₐ _ from rfl,s.D.W.coeff_seq,s.D.W.coeff_wire]; rfl
  have eq : s.D.W.coeff q t = s.D.W.coeff g t ≫ₐ A.map snd := by
    rw [show q = _ ≫ₐ _ from rfl,s.D.W.coeff_seq,s.D.W.coeff_wire]; rfl
  have sq : s.D.W.coeff p t ≫ₐ u = s.D.W.coeff q t := by
    rw [ep,eq]
    refine Mor.ext fun x => ?_
    have : s.D.W.coeff g t x ∈ A.graphSb u := hu ▸ (show _ ∈ (s.D.W.coeff g t).range from ⟨x,rfl⟩)
    rw [A.mem_graphSb] at this
    simpa only [Mor.seq_apply] using this
  have epi : (s.D.W.coeff p t).Epic := by
    rw [Mor.epic_iff_range, ep, Mor.range_seq, hu]
    exact top_unique fun x _ =>
      ⟨A.pair x (u x),(A.pair_mem_graphSb ..).mpr rfl,A.fst_pair ..⟩
  have hp : Above k p := hg.seq h (wire h _)
  have hq : Above k q := hg.seq h (wire h _)
  obtain ⟨r,hr,er⟩ := hp.cancel h
  have hh := congrArg (fun m => s.D.W.coeff m t) er
  simp only [Wires.coeff_seq] at hh
  have rpeq : s.D.W.coeff r t ≫ₐ s.D.W.coeff p t = aid _ :=
    epi.cancel.mp (by rw [hh,Mor.seq_aid])
  exact ⟨_,hr.seq h hq,by rw [Wires.coeff_seq, ← sq, ← Mor.seq_assoc,rpeq,Mor.aid_seq]⟩

end Above
end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
