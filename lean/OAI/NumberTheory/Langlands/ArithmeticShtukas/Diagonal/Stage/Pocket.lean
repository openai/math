module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Quiet
public import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
# Geometry on rails
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Stage
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}
    {P : WireSys K} {B : ChartBook S} {M : PackOn B K}
    {g : Console M P G}
    {X Y Z : K}

theorem monic_of_retract {C : Ac.{0}} [Abel C] {U V : C} {f : Mor U V} {q : Mor V U}
    (h : f ≫ₐ q = aid _) : f.Monic := by
  intro x y he
  simpa only [← Mor.seq_apply, h, Mor.aid_apply] using congrArg q.act he

section
variable {L L' L'' : s.D.N} (t)

theorem actSlot_seq (X : K) (f : s.D.W.Mat L L') (g : s.D.W.Mat L' L'') :
    s.actSlot t X (f ≫ₐ g) = s.actSlot t X f ≫ₐ s.actSlot t X g := by
  rw [actSlot,Active.wl_seq,Wires.coeff_seq]; rfl

theorem actSlot_aid (X : K) (L : s.D.N) :
    s.actSlot t X (aid (s.D.W.wire L)) = aid _ := by
  rw [actSlot,Active.wl_aid,Wires.coeff_aid]

theorem actSlot_wire (X : K) (f : Mor L L') :
    s.actSlot t X (s.D.W.wire.map f) = s.projectSlot t X f := by
  rw [actSlot,Active.wl_passive,Wires.coeff_wire]; rfl

theorem actSlot_nat (f : Mor X Y) (m : s.D.W.Mat L L') :
    (s.reel t L).map f ≫ₐ s.actSlot t Y m = s.actSlot t X m ≫ₐ (s.reel t L').map f := by
  unfold actSlot
  rw [s.D.R.coeff_wl,s.D.R.coeff_wl]
  exact ((s.D.R.activeAt t).wl_natural (s.root.map f) _).symm

def transport (m : s.D.W.Mat L L') : AT (s.reel t L) (s.reel t L') where
  app X := s.actSlot t X m
  natural f := actSlot_nat _ f _

end

namespace Pocket

variable {r : Rail s} (e : Pocket P r t) {a b A : ℝ}

def extend (a b : ℝ) : s.D.W.Mat (r.T a) (r.T b) :=
  e.place a ≫ₐ s.D.W.wire.map (r.read b)

theorem act_extend (a b) (X : K) :
    s.actSlot t X (e.extend a b) =
      s.actSlot t X (e.place a) ≫ₐ s.projectSlot t X (r.read b) := by
  rw [extend,actSlot_seq,actSlot_wire]

namespace Fits
variable {e} (h : e.Fits A)
include h

theorem place_proj (hb : b ∈ Set.Icc 0 A) (X) :
    s.actSlot t X (e.place b) ≫ₐ s.projectSlot t X (r.read b) = aid _ := by
  rw [← actSlot_wire, ← actSlot_seq,h.read hb,actSlot_aid]

theorem monic (hb : b ∈ Set.Icc 0 A) (X) :
    (s.actSlot t X (e.place b)).Monic :=
  monic_of_retract (h.place_proj hb _)

theorem proj_place (hb : b ∈ Set.Icc 0 A)
    {v : El (s.slip t r.L X)} (hv : v ∈ e.endpt b X) :
    s.actSlot t X (e.place b) (s.projectSlot t X (r.read b) v) = v := by
  rw [← h.endpt hb] at hv
  rcases hv with ⟨x,rfl⟩
  rw [← Mor.seq_apply (s.actSlot _ _ _), h.place_proj hb, Mor.aid_apply]

theorem placed (hb : b ∈ Set.Icc 0 A) (p : P.pred X) :
    (s.actSlot t X (e.place b)).push (e.projected b p) = e.film b p := by
  ext v
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    rwa [h.proj_place hb (h.within hb p hw)]
  · intro hv
    exact ⟨_,⟨_,hv,rfl⟩,h.proj_place hb (h.within hb p hv)⟩

theorem projected_len (hb : b ∈ Set.Icc 0 A) (p : P.pred X) :
    (len s.D.C).sb (e.projected b p) = (len s.D.C).sb (e.film b p) := by
  rw [← h.placed hb, Length.sb_push_monic _ (h.monic hb _)]

theorem projected_mono (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ A) (p : P.pred X) :
    (s.actSlot t X (e.extend a b)).push (e.projected a p) ≤ e.projected b p := by
  rw [act_extend,Mor.seq_push,h.placed ⟨ha,hab.trans hb⟩]
  exact Mor.push_mono _ (h.mono ha hab hb p)

theorem onto_flag (ha : a ∈ Set.Icc 0 A) (b : ℝ) (X : K) :
    (s.actSlot t X (e.extend a b)).range = e.flag b a X := by
  rw [act_extend,Mor.range_seq,h.endpt ha]; rfl

theorem extend_split (rail : r.Intervals t A)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ A) :
    ∃ p, e.extend a b ≫ₐ s.D.W.wire.map p = aid _ := by
  obtain ⟨p,hp,-⟩ := rail.grade ha hab hb
  refine ⟨p,?_⟩
  rw [extend,Mor.seq_assoc, ← AF.map_seq,hp,h.read ⟨ha,hab.trans hb⟩]

end Fits

end Pocket

@[instance_reducible] def road (s : Stage σ S) (b : ℝ) : AF K s.D.C :=
  s.root.toAF.seq (s.D.W.eval b)

@[instance_reducible] def railF (s : Stage σ S) (L : s.D.N) : AF K s.D.N :=
  s.root.toAF.seq (tRight L)

namespace Pocket

open Coupling
variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
    (k : Sky s G H) (g : Console M P G)
    {r : Rail s} (e : Pocket P r t) {a b : ℝ}

def couple (b a : ℝ) : Coupling (s.road b) (s.reel t (r.T b)) :=
  trial (I := Unit) ⟨bare k g b,fun _ => Depths.D (b-a) _⟩
    ⟨e.projected b,fun _ => e.flag b a _⟩

theorem couple_cut (b a : ℝ) (p : P.pred X) :
    (e.couple k g b a).Rel (bare k g b p) (e.projected b p) :=
  trial_cut _ _ _

theorem couple_flag (b a : ℝ) (X : K) :
    (e.couple k g b a).Rel (Depths.D (b-a) _) (e.flag b a X) :=
  trial_mark _ _ ()

variable {k g e}

theorem Runs.len (h : e.Runs k g b a) {p q}
    (hp : (e.couple k g b a).Rel (X := X) p q) :
    (len s.D.C).sb p = (len s.D.C).sb q := by
  rcases hp with ⟨j,rfl,rfl⟩
  exact (h j).symm

end Pocket

theorem same {C : Ac.{0}} [Abel C] [Measured C] {U : C} {p q : Sb U}
    (h : p ≤ q) (e : (len C).sb q ≤ (len C).sb p) : p = q := by
  by_contra hn
  exact (Measured.faithful.sb_strictMono _ (lt_of_le_of_ne h hn)).not_ge e

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
    {k : Sky s G H} {r : Rail s} {e : Pocket P r t} {a b : ℝ}

theorem Pocket.Runs.functional (h : e.Runs k g b a) :
    (e.couple k g b a).Functional := by
  intro X p q q' hq hq'
  have both := h.len ((e.couple k g b a).inf hq hq')
  rw [inf_idem] at both
  exact (same inf_le_left (by rw [← h.len hq,both])).symm.trans
    (same inf_le_right (by rw [← h.len hq',both]))

theorem Pocket.Runs.graph (h : e.Runs k g b a) {p : P.pred (bip X Y)} {f}
    (hp : bare k g b p = (s.road b).graphSb f) :
    ∃ u, e.projected b p = (s.reel t (r.T b)).graphSb u := by
  have c := e.couple_cut k g b a p
  rw [hp] at c
  obtain ⟨u,hu⟩ := Coupling.Functional.graph h.functional c
  exact ⟨_,hu.symm⟩

end Stage

namespace Stage

open bip

section
variable {K C : Ac.{0}} [Abel C] [Measured C]
    (F : AF K C) {X Y : K}

theorem fst_len_graph (f : Mor (F X) (F Y)) :
    (len C).sb ((F.map fst).push (F.graphSb f)) = len C (F X) := by
  rw [show (F.map fst).push (F.graphSb f) = ⊤ from
    top_unique fun x _ => ⟨F.pair x (f x),by simp,by simp⟩, Length.sb_top]

theorem graph_by_length (q : Sb (F (bip X Y)))
    (hf : len C (F X) ≤ (len C).sb ((F.map fst).push q))
    (hq : (len C).sb q = len C (F X)) :
    ∃ u, q = F.graphSb u := by
  have ef : (F.map fst).push q = ⊤ := same le_top (by rwa [Length.sb_top])
  have ker := Length.sb_push_add (len C) (F.map fst) q
  rw [hq,ef,Length.sb_top] at ker
  have ek : q ⊓ (F.map fst).ker = ⊥ :=
    (same bot_le (by rw [Length.sb_bot]; linarith)).symm
  have total (x) : ∃! y, F.pair x y ∈ q := by
    obtain ⟨z,hz,rfl⟩ := show x ∈ (F.map fst).push q from ef.symm ▸ Sb.mem_top x
    refine ⟨F.map snd z,by simpa,?_⟩
    intro y hy
    have h' : F.pair (F.map fst z) y - z ∈ q ⊓ (F.map fst).ker :=
      ⟨q.sub_mem hy hz, by simp⟩
    rw [ek,Sb.mem_bot,sub_eq_zero] at h'
    simpa using congrArg (F.map snd).act h'
  obtain ⟨u,hu⟩ := F.of_total q total
  exact ⟨_,hu.symm⟩

end

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
    {σ : SpoolData K} {s : Stage σ S} {t : ℝ}
    {P : WireSys K} {B : ChartBook S} {M : PackOn B K}
    {g : Console M P G}
    {X Y Z : K}

theorem Pocket.Fits.image {r : Rail s} {e : Pocket P r t} {b A} (h : e.Fits A)
    (hb : b ∈ Set.Icc 0 A) (p : P.pred X) (u : Mor X Y) :
    (len s.D.C).sb (((s.reel t (r.T b)).map u).push (e.projected b p)) =
    (len s.D.C).sb (((s.reel t r.L).map u).push (e.film b p)) := by
  rw [← h.placed hb, ← Mor.seq_push, ← actSlot_nat, Mor.seq_push,
      Length.sb_push_monic _ (h.monic hb _)]

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}] {k : Sky s G H}
    {d : ℝ} {ζ : Tie G H} {D : s.Dial P t}

theorem Dial.Works.y_graph (h : Works k g d ζ D) {b}
    (hb : 0 < b) (hb' : b ≤ t + 2*d)
    {p : P.pred (bip X Y)} {f}
    (hp : bare k g b p = (s.road b).graphSb f) :
    ∃ u, D.y.projected b p = (s.reel t (D.rail.T b)).graphSb u := by
  obtain ⟨u,hu⟩ := Pocket.Runs.graph (h.runs hb hb' ⟨le_rfl,hb.le⟩) hp
  have H : b ∈ Set.Icc 0 (t + 2*d) := ⟨hb.le,hb'⟩
  apply graph_by_length
  · rw [← fst_len_graph _ u, ← hu,h.x.image H,h.y.image H]
    exact h.image H _ _
  · rw [h.y.projected_len H,h.volume H, ← h.x.projected_len H,hu,
        AF.len_graphSb]

end Stage

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
