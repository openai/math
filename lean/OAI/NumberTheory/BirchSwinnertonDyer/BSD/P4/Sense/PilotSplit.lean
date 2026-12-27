module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Pilot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SharpPays
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SplitFee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Return
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone.ZoneColors

/-!
# Splitting out a color of a crossing

Colors here are matrices modulo the sensor precision, with the
orientation of the crossing. For each matrix color M a projector
on the edge slot (with fee). The fee is the prescribed pair plus
an excess duration at the x axis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory Surf Disk LegTwist
open scoped SharedCat.Cut Classical

variable {I : Type} {p : Nat.Primes} {n : ℕ}

namespace Crossing

def color (r : Crossing I) (p : Nat.Primes) (n : ℕ) (g : GQ) : r.Colors p n :=
  ((r.rep p).clip n).act (r.o.dest g g⁻¹)

lemma color_level (r : Crossing I) (p : Nat.Primes) (n : ℕ) :
    ∃ F : Level, Function.FactorsThrough (r.color p n) F.res := by
  let f := r.color p n
  have hf : IsLocallyConstant f :=
    ((r.rep p).clip_act_lc n).comp_continuous
      (show Continuous (fun g : GQ => r.o.dest g g⁻¹) by
        cases r.o
        · exact continuous_id
        · exact continuous_inv)
  have hg : IsLocallyConstant (fun z : GQ × GQ => (f z.1,f z.2)) :=
    (hf.comp_continuous continuous_fst).prodMk (hf.comp_continuous continuous_snd)
  have hk : IsCompact {z : GQ × GQ | f z.1 ≠ f z.2} :=
    (isOpen_compl_iff.mp (hg {z | z.1 ≠ z.2}ᶜ)).isCompact
  let U (F : Level) := {z : GQ × GQ | F.res z.1 = F.res z.2}ᶜ
  have hm : Monotone U :=
    fun _ _ hl => Set.compl_subset_compl.mpr fun ⟨_,_⟩ (he : _ = _) => by
      change _ = _
      simpa only [Level.restr_res] using congrArg (Level.restr hl) he
  obtain ⟨F,hF⟩ := hk.elim_directed_cover U
    (fun F => (isClosed_eq (F.continuous_res.comp continuous_fst)
      (F.continuous_res.comp continuous_snd)).isOpen_compl) (by
      intro z hz
      rw [Set.mem_iUnion]
      apply not_forall.mp
      intro he
      apply hz
      apply congrArg f
      ext x
      obtain ⟨F,t,rfl⟩ := Level.exists_coe x
      rw [← Level.coe_res, ← Level.coe_res, he F]) hm.directed_le
  exact ⟨F, fun g h he => by_contra fun hn => hF (a := (g,h)) hn he⟩

private lemma exists_gate (r : Crossing I) (M : r.Colors p n) (E : Cut Seam) :
    ∃ a : Cut Seam, ∀ z, a.val z = if r.color p n z.g = M then E.val z else 0 := by
  obtain ⟨F,hF⟩ := r.color_level p n
  choose d hd using F.surjective_res
  refine ⟨∑ g : F.G, if r.color p n (d g) = M then WZone.pieceEdge F E g else 0, ?_⟩
  intro z
  let φ : Cut Seam →+ ℝ := ⟨⟨fun e => e.val z, rfl⟩, fun _ _ => rfl⟩
  change φ _ = _
  rw [map_sum, Finset.sum_eq_single (F.res z.g)]
  · have hc : r.color p n (d (F.res z.g)) = r.color p n z.g := hF (hd _)
    rw [hc]
    split
    · change (WZone.pieceEdge ..).val z = _
      rw [WZone.pieceEdge_apply,ite_eq_left rfl]
    · rfl
  · intro g _ hg
    split
    · change (WZone.pieceEdge ..).val z = _
      rw [WZone.pieceEdge_apply,ite_eq_right (Ne.symm hg)]
    · rfl
  · simp

private lemma color_congr (r : Crossing I) {g h : GQ}
    (he : r.A.coeff.act p g = r.A.coeff.act p h) :
    r.color p n g = r.color p n h := by
  rw [color,color,MatRep.clip_act,MatRep.clip_act]
  refine congrArg (Matrix.map · _) ?_
  cases r.o
  · exact he
  · rw [Dir.dest_toY, Dir.dest_toY, ← MatRep.inv_act, ← MatRep.inv_act]
    exact congrArg Inv.inv he

private lemma split (r : Crossing I) (M : r.Colors p n) (E : Cut Seam) :
    ∃ a b : Cut Seam, a + b = E ∧
      (∀ D ≤ E, ∀ N : r.Colors p n, r.Solid D N →
        if M = N then D ≤ a else D ≤ b) ∧
      SplitFee.Distinct p r.A.coeff b a := by
  obtain ⟨a,ha⟩ := r.exists_gate M E
  have ae : a ≤ E := by intro z; rw [ha]; split; exact le_rfl; exact E.2 z
  let b := Cut.diff ae
  have e := Cut.add_diff ae
  have hb (z) : b.val z = if r.color p n z.g = M then 0 else E.val z := by
    unfold b
    rw [Cut.coe_diff,Seam.toProfile_sub,Profile.sub_apply,ha]
    split <;> simp
  refine ⟨a,b,e,?_,?_⟩
  · intro D hD N hN
    split
    · next eq =>
      intro z
      by_cases hz : 0 < D.val z
      · rw [ha,color,ite_eq_left ((hN z hz).trans eq.symm)]
        exact hD z
      · exact (not_lt.mp hz).trans (a.2 z)
    · next ne =>
      intro z
      by_cases hz : 0 < D.val z
      · rw [hb,ite_eq_right (fun eq => ne (eq.symm.trans (hN z hz)))]
        exact hD z
      · exact (not_lt.mp hz).trans (b.2 z)
  · intro x y hx hy eq
    rw [hb,r.color_congr eq] at hx
    rw [ha] at hy
    split at hx <;> simp_all only [_root_.ite_false, lt_self_iff_false]

end Crossing

lemma projector_pair {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C] {F : T ⥤ C} {p q r g : Cut T}
    (h : p + q = r)
    (hr : QSlot.Reg (QSlot F [p]) q) (hk : QSlot.Killed (QSlot F [q,p]) g)
    (hp : QSlot.Restr F [r] [p]) (hq : QSlot.Restr F [r] [q]) :
    ∃ f : Sat (QSlot F [r]) (QSlot F [r]) g.val,
      f.descend hp hp = (Sat.id _).relax g.2 ∧ f.descend hq hq = 0 := by
  obtain ⟨a,ha,hb⟩ := QSlot.returns_pair h hr hk
  let i := QSlot.shrink F (le_self_add.trans h.le)
  refine ⟨a.prepend i, (Sat.descend_eq_iff ..).mpr ?_, (Sat.descend_eq_iff ..).mpr ?_⟩
  · intro x y e
    rw [← ha,Sat.prepend_app,Sat.append_app,Category.assoc]
  · intro x y e
    rw [Sat.prepend_app,Category.assoc]
    change _ = _ ≫ (a.append (QSlot.shrink F (le_add_self.trans h.le))).app x y e
    rw [hb,Sat.zero_app,Sat.zero_app,Limits.comp_zero,Limits.comp_zero]

variable {R : Realization} [R.World] [Finite I] [LinearOrder I] (S : Sense R p I)

def Crossing.Select (r : Crossing I) (E : Cut Seam) (M : r.Colors p S.n) (z : Wrd I)
    (g : Cut (STw p I)) : Prop :=
  ∃ f : Sat (S.slot z (r.seam p E)) (S.slot z (r.seam p E)) g.val,
    ∀ D (h : D ≤ E) (N : r.Colors p S.n), r.Solid D N →
      f.descend (S.restr_seam r h z) (S.restr_seam r h z) =
      if M = N then (Sat.id _).relax g.2 else 0

private lemma select_aux (r : Crossing I) {E : Cut Seam} {P Q : Cut Pole}
    (hc : E.val.Compact) (hp : SharpPays p r.A.coeff E.val P.val Q.val)
    (M : r.Colors p S.n) (z : Wrd I) :
    ∃ t, Crossing.Select S r E M z
      (STw.ordPin p r.x P + STw.ordPin p r.y Q +
        STw.ordPin p r.x (WKey.duration (.finite (ratPlace p)) t)) := by
  obtain ⟨a,b,e,hm,hd⟩ := r.split M E
  have al : a ≤ E := le_self_add.trans e.le
  have bl : b ≤ E := le_add_self.trans e.le
  have ha := WZone.compact_of_le hc al
  have hb := WZone.compact_of_le hc bl
  have e' : b.val + a.val = E.val := (add_comm ..).trans (congrArg Subtype.val e)
  rw [← e'] at hp
  obtain ⟨t,hk⟩ := SplitFee.split (P := P) (Q := Q) S r.ne hb ha hd hp
  have hr := S.regular_edge_pair z r.ne hb ha hd.apart _ _ (.refl _)
  have he : (edgeCut r.x r.y a : Cut (STw p I)) + edgeCut r.x r.y b = edgeCut r.x r.y E := by
    rw [←e]; exact (map_add (TMap.ofHom (pair r.x r.y)).cut a b).symm
  obtain ⟨f,fa,fb⟩ := projector_pair he hr (hk z) (S.restr_seam r al z) (S.restr_seam r bl z)
  refine ⟨t,f,?_⟩
  intro D h N hN
  have hl := hm D h N hN
  split at hl
  · next eq =>
      have := congrArg (fun u => u.descend (S.restr_seam r hl z) (S.restr_seam r hl z)) fa
      rw [ite_eq_left eq]
      simpa only [Sat.descend_descend,Sat.descend_relax,Sat.descend_id] using! this
  · next ne =>
      have := congrArg (fun u => u.descend (S.restr_seam r hl z) (S.restr_seam r hl z)) fb
      rw [ite_eq_right ne]
      simpa only [Sat.descend_descend,Sat.descend_zero] using! this

open Filter in
lemma select (r : Crossing I) {E : Cut Seam} {P Q : Cut Pole}
    (hc : E.val.Compact) (hp : SharpPays p r.A.coeff E.val P.val Q.val) (z : Wrd I) :
    ∃ m : ℕ, ∀ M : r.Colors p S.n, Crossing.Select S r E M z
      (STw.ordPin p r.x P + STw.ordPin p r.y Q + m • S.net.c r.x) := by
  refine (show ∀ᶠ m : ℕ in atTop, ∀ M : r.Colors p S.n, Crossing.Select S r E M z
    (STw.ordPin p r.x P + STw.ordPin p r.y Q + m • S.net.c r.x) from eventually_all.mpr ?_).exists
  intro M
  obtain ⟨t,f,hf⟩ := S.select_aux r hc hp M z
  obtain ⟨k,hk⟩ := STw.exists_ofTT_le_exp_nat p r.x t.val
  rw [STw.ofTT_unary] at hk
  filter_upwards [eventually_ge_atTop k] with m hm
  have le : STw.ordPin p r.x P + STw.ordPin p r.y Q +
        STw.ordPin p r.x (WKey.duration (.finite (ratPlace p)) t) ≤
      STw.ordPin p r.x P + STw.ordPin p r.y Q + m • S.net.c r.x := by
    rw [nsmul_net_c]
    exact add_le_add le_rfl (le_trans (b := STw.exp p r.x k) hk
      ((STw.exp_le ..).mpr (by exact_mod_cast hm)))
  refine ⟨f.relax le,fun D h N hN => ?_⟩
  rw [Sat.descend_relax,hf D h N hN]
  split
  · rw [Sat.relax_relax]
  · rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
