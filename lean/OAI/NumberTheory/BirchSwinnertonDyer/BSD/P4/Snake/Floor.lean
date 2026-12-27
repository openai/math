module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Margin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale

/-!
# Regularity and pricing of all basic slots

A `Floor` records the geometric properties of a diagram at a window:
the frame rules, and regularity for ordinary forests. This implies
regularity (also with any extra pin first) and margin on any snake forest,
including lists with inactive or moot edges.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


open QSlot hiding map_zero
variable {D D' : Type*} [Category* D] [Category* D'] [Abelian D] [Abelian D']

variable {W : WX C}

abbrev Clean (W : WX C) :=
  P2.Forest (LegTwist.Mark false) (LegTwist.Edge (fun q => edge q.val))
    (A := Cut W.T) (I := W.I)

structure Floor (W : WX C) (Y : W.T ⥤ D) : Prop where
  clean {ps} : Clean W ps → Regular Y ps
  rules : W.EdgeRules Y

lemma Floor.of_iso {Y Z : W.T ⥤ D} (h : Floor W Y) (i : Y ≅ Z) : Floor W Z where
  clean f := (h.clean f).of_iso i
  rules _ _ _ r :=
    ⟨(h.rules r).1.of_iso i, (h.rules r).2.of_iso (QSlot.mapIso _ i)⟩

lemma Floor.map {Y : W.T ⥤ D} (h : Floor W Y)
    (K : D ⥤ D') [PreservesFiniteLimits K] [PreservesFiniteColimits K] :
    Floor W (Y ⋙ K) where
  clean f := (h.clean f).map K
  rules _ _ _ r := ⟨(h.rules r).1.map K, ((h.rules r).2.map K).of_iso
    (asIso (QSlot.comparison _ _ _)).symm⟩

namespace Perf
open scoped List

variable (X : Perf C T v u)
variable {F G : List (Edge ℝ)}

lemma clean_cuts (h : Lit (o.axes T) F) (f : Forest F) :
    Clean (X.W o) (X.cuts (o.axes T) F) :=
  (X.cuts_free _ (fun _ => id) h f).base

lemma clean_pin (h : Lit (o.axes T) F) (f : Forest F)
    (i) (p : Cut (X.W o).P) :
    Clean (X.W o) (LegTwist.pinCut i p :: X.cuts (o.axes T) F) :=
  (X.cuts_free _ (fun _ => id) h f).cons_mark (.pin p)

variable {R : Type*} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
variable (Y : R ⥤ D) (μ : Cut (X.W o).T →+o Cut R)

private lemma perm_lit (s) (f : Forest F) :
    ∃ G, Lit s G ∧ Forest G ∧
      ∃ n, X.cuts s F ~ (List.replicate n 0 ++ X.cuts s G) := by
  classical
  let G := F.filter (fun e => decide (Live s e))
  let H := F.filter (fun e => !(decide (Live s e)))
  have e : F ~ H ++ G := (List.filter_append_perm ..).symm.trans List.perm_append_comm
  have g : Forest G := List.Nodup.sublist ((List.filter_sublist).map _) f
  refine ⟨G,fun _ h => by simpa using (List.mem_filter.mp h).2, g, H.length, ?_⟩
  have q : List.replicate H.length 0 = H.map (X.cut s) := by
    symm
    exact List.map_eq_replicate_iff.mpr fun _ h => X.cut_dead (by simpa using (List.mem_filter.mp h).2)
  rw [q, cuts, cuts, ← List.map_append]
  exact e.map _

lemma regular_of_lit (f : Forest F) (ps : List (Cut (X.W o).T))
    (h : ∀ G, Lit (o.axes T) G → Forest G →
      Regular Y ((ps ++ X.cuts (o.axes T) G).map μ)) :
    Regular Y ((ps ++ X.cuts (o.axes T) F).map μ) := by
  obtain ⟨G,l,g,n,p⟩ := X.perm_lit (o.axes T) f
  have p' := ((List.Perm.append_left ps p).trans List.perm_append_comm).map μ
  apply Regular.subperm _ p'.subperm
  rw [List.append_assoc,List.map_append,List.map_replicate,map_zero]
  clear p' p
  induction n with
  | zero =>
    rw [List.replicate_zero,List.nil_append]
    exact (h _ l g).subperm (List.perm_append_comm.map _).subperm
  | succ _ ih =>
    rwa [List.replicate_succ,List.cons_append,regular_cons_zero]

lemma regular_of_lit_same (Z : (X.W o).T ⥤ D)
    (f : Forest F) (ps : List (Cut (X.W o).T))
    (h : ∀ G, Lit (o.axes T) G → Forest G →
      Regular Z (ps ++ X.cuts (o.axes T) G)) :
    Regular Z (ps ++ X.cuts (o.axes T) F) := by
  simpa using X.regular_of_lit Z (.id _) f ps (by simpa)

lemma shard_killed (r : ∀ ⦃p q g⦄, FrameRule p q g →
    Killed (QSlot Y [μ (LegTwist.plainCut p), μ (LegTwist.plainCut q)])
      (μ (LegTwist.plainCut g)))
    {d g} (k : T.scene.guard e d g) {n} (hn : 0 < n) :
    Killed (QSlot Y [μ (X.shard (o.axes T) e n), μ (X.shard (o.axes T) d n)])
      (μ (X.shard (o.axes T) g (3*n))) := by
  by_cases l : Live (o.axes T) e ∧ Live (o.axes T) d
  · obtain ⟨p,q,g,m,t,u,v⟩ := X.rule k l.1 l.2 hn
    rw [← t, ← u, ← v]; exact r m
  have z : 0 ∈ [μ (X.shard (o.axes T) e n), μ (X.shard (o.axes T) d n)] := by
    rcases not_and_or.mp l with h|h <;> simp [X.shard_dead h]
  exact (QSlot.killed Y z).mono (Subtype.property _)

lemma cuts_restr (r : ∀ ⦃p q g⦄, FrameRule p q g →
    Killed (QSlot Y [μ (LegTwist.plainCut p), μ (LegTwist.plainCut q)])
      (μ (LegTwist.plainCut g)))
    (h : T.scene.Covers G F) :
    Restr Y ((X.cuts (o.axes T) F).map μ) ((X.cuts (o.axes T) G).map μ) := by
  intro c hc
  obtain ⟨c,b,rfl⟩ := List.mem_map.mp hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp b
  have t := h e he
  clear hc he b
  induction t with
  | mem a => exact QSlot.killed Y (List.mem_map_of_mem (List.mem_map_of_mem a))
  | @guard e d g k _ _ i j =>
    have a := X.shard_killed Y μ r k Nat.one_pos
    rw [shard_one,shard_one,mul_one] at a
    have b : X.shard (o.axes T) g 3 ≤ X.cut (o.axes T) g := by
      rw [cut, ← T.scene.full g (show 0 < 3 from by decide), shard]
      exact map_rel _ (le_self_nsmul (show 0 ≤ T.scene.slice g 3 from (T.scene.slice g 3).2) (by decide))
    exact (a.mono (map_rel _ b)).res (by simp [i,j])

end Perf

namespace Floor
variable (X : Perf C T v u) (o : Voice) {Y : (X.W o).T ⥤ D} (h : Floor (X.W o) Y)
variable {F G : List (Edge ℝ)}
include h

lemma margin {e f g} (k : T.scene.guard e f g) {n} (hn : 0 < n) :
    Killed (QSlot Y [X.shard (o.axes T) e n, X.shard (o.axes T) f n])
      (X.shard (o.axes T) g (3*n)) :=
  X.shard_killed (o := o) Y (.id _) (fun _ _ _ r => (h.rules r).2) k hn

lemma restr (p : T.scene.Covers G F) :
    Restr Y (X.cuts (o.axes T) F) (X.cuts (o.axes T) G) := by
  simpa using X.cuts_restr (o := o) Y (.id _) (fun _ _ _ r => (h.rules r).2) p

lemma regular (f : Forest F) : Regular Y (X.cuts (o.axes T) F) :=
  X.regular_of_lit_same Y f [] (fun _ l g => h.clean (X.clean_cuts l g))

lemma regular_pinCut (f : Forest F) (i) (p : Cut (X.W o).P) :
    Regular Y (LegTwist.pinCut i p :: X.cuts (o.axes T) F) :=
  X.regular_of_lit_same Y f [LegTwist.pinCut i p] fun _ l g =>
    h.clean (X.clean_pin l g _ _)

lemma regular_pole (f : Forest F) (i a) :
    Regular Y ((X.W o).poleCut i a :: X.cuts (o.axes T) F) :=
  h.regular_pinCut X o f _ ((X.W o).batch a)

lemma reg (f : Forest F) {s p} (k : (X.W o).Pins s p) :
    Reg (QSlot Y (X.cuts (o.axes T) F)) p := by
  induction k with
  | zero => exact reg_zero _
  | poleCut => exact (h.regular_pole X o f _ _).head
  | add _ _ a b => exact a.add b

lemma credit_edge (l : Live (o.axes T) e) {a b} (p : X.Pays e a b) :
    Sat.Credit (QSlot Y (X.cuts (o.axes T) [e])) (X.stride o l a b - X.price o l) := by
  have t := h.rules.credit_edge (X.spoke_ctrl e) l.lt'.ne p
  rw [map_sub] at t
  rw [Perf.cuts,List.map_singleton,X.cut_live l,Perf.stride,sub_right_comm]
  exact t

lemma credit (f : Forest F) (l : Live (o.axes T) e) (r : T.scene.Covers F [e])
    {a b} (p : X.Pays e a b) :
    Sat.Credit (QSlot Y (X.cuts (o.axes T) F)) (X.stride o l a b - X.price o l) := by
  let W := X.W o
  let d := W.denom l.src l.dst a (b - X.ticket e)
  have z : 0 ≤ X.stride o l a b - X.price o l + d := by
    rw [Perf.stride, sub_right_comm, Perf.price, ← map_sub]
    dsimp [d]; erw [W.denom_balance]
    exact (W.denom ..).property
  exact (((h.credit_edge X o l p).slides z).descend
    (h.restr X o r)).credit (h.reg X o f (.denom (Set.mem_univ _) (Set.mem_univ _) ..))

lemma credit_step (f : Forest F) (l : Live (o.axes T) e) (r : T.scene.Covers F [e]) :
    Sat.Credit (QSlot Y (X.cuts (o.axes T) F))
      (X.step o l - (X.price o l + X.fuel o l)) := by
  have t := h.credit X o f l r (X.pays l.active)
  rw [Perf.stride,map_sub] at t
  rw [Perf.step,Perf.stride,Perf.fuel,add_comm (X.price ..), ← sub_sub,
    sub_right_comm _ ((X.W o).pole l.src _)]
  exact t

lemma credit_save (f : Forest F) (l : Live (o.axes T) e) (r : T.scene.Covers F [e]) :
    Sat.Credit (QSlot Y (X.cuts (o.axes T) F))
      (X.step o l - X.gratuity o l - (X.price o l + X.fuel o l)) := by
  have t := h.credit X o f l r (X.pays_bonus l.active)
  rw [Perf.stride,map_sub,map_sub] at t
  rw [Perf.step,Perf.stride,Perf.fuel,add_comm (X.price ..), ← sub_sub,
    sub_right_comm _ ((X.W o).pole l.src _), sub_right_comm _ ((X.W o).pole l.src _)]
  exact t

end Floor

namespace Perf
variable (X : Perf C T v u) (o : Voice)

/-- Twist bounded by a pin denominator. -/
def Clears (d : (X.W o).T) : Prop :=
  ∃ p, (X.W o).Pins Set.univ p ∧ d ≤ p.val

namespace Clears
variable {X o} {d d' : (X.W o).T}

lemma mono (h : X.Clears o d') (le : d ≤ d') : X.Clears o d :=
  let ⟨p,q,l⟩ := h; ⟨p,q,le.trans l⟩

lemma add (a : X.Clears o d) (b : X.Clears o d') : X.Clears o (d+d') :=
  let ⟨p,q,l⟩ := a; let ⟨p',q',l'⟩ := b
  ⟨p+p',q.add q',add_le_add l l'⟩

lemma regular {Y : (X.W o).T ⥤ D} (a : X.Clears o d) (h : Floor (X.W o) Y)
    {F} (f : Forest F) :
    ∃ p : Cut (X.W o).T, Reg (QSlot Y (X.cuts (o.axes T) F)) p ∧ d ≤ p.val :=
  let ⟨p,q,l⟩ := a; ⟨p,h.reg X o f q,l⟩

lemma pole (i a) : X.Clears o ((X.W o).pole i a) :=
  ⟨_,.poleCut (Set.mem_univ i) a,map_rel _ le_sup_left⟩

lemma zero : X.Clears o 0 := ⟨0,.zero,le_rfl⟩

lemma neg_pole (i a) : X.Clears o (-(X.W o).pole i a) := by
  rw [← map_neg]; exact pole ..

lemma price (l : Live (o.axes T) e) : X.Clears o (X.price o l) := pole ..
lemma fuel (l : Live (o.axes T) e) : X.Clears o (X.fuel o l) := pole ..
lemma gratuity (l : Live (o.axes T) e) : X.Clears o (X.gratuity o l) := pole ..

lemma stride (l : Live (o.axes T) e) (a b) : X.Clears o (X.stride o l a b) := by
  rw [Perf.stride,sub_eq_add_neg]; exact add (pole ..) (neg_pole ..)

lemma neg_stride (l : Live (o.axes T) e) (a b) : X.Clears o (-X.stride o l a b) := by
  rw [Perf.stride,neg_sub,sub_eq_add_neg]; exact add (pole ..) (neg_pole ..)

lemma step (l : Live (o.axes T) e) : X.Clears o (X.step o l) := stride ..
lemma neg_step (l : Live (o.axes T) e) : X.Clears o (-X.step o l) := neg_stride ..

end Clears
end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
