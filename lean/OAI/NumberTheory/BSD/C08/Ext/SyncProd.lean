module

public import OAI.NumberTheory.BSD.C08.Ext.SyncLat
public import OAI.NumberTheory.BSD.C08.Pose.Add
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.C08.Pose.Price

/-!
# Synchronization: finite direct sums, prices

Includes closure of Deck codes under direct sums. These PP operations reduce
to (finite) meets and preimages under the projections.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} (D : Deck G)
variable {B : D.A.Bundle}

section
variable {ι : Type*} {s : Finset ι} {U : ι → B.Cut}

theorem code_finset_inf (hb : B.Neutral) (h : ∀ j ∈ s, D.Code B (U j)) :
    D.Code B (s.inf U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.code_top hb
  | @insert j s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨h, g⟩ := h
    simpa using h.inf (ih g)

theorem tr_finset_inf (hb : B.Neutral) (h : ∀ j ∈ s, D.Code B (U j)) (z) :
    D.tr B (s.inf U) z = s.inf (fun j => D.tr B (U j) z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.tr_top hb z
  | @insert j s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨h, g⟩ := h
    rw [Finset.inf_insert, D.tr_inf h (D.code_finset_inf hb g), ih g, Finset.inf_insert]

theorem code_finset_sup (hb : B.Neutral) (h : ∀ j ∈ s, D.Code B (U j)) :
    D.Code B (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.code_bot hb
  | @insert j s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨h, g⟩ := h
    simpa using h.sup (ih g)

theorem tr_finset_sup (hb : B.Neutral) (h : ∀ j ∈ s, D.Code B (U j)) (z) :
    D.tr B (s.sup U) z = s.sup (fun j => D.tr B (U j) z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.tr_bot hb z
  | @insert j s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨h, g⟩ := h
    rw [Finset.sup_insert, D.tr_sup h (D.code_finset_sup hb g), ih g, Finset.sup_insert]

end

section
variable {C : D.A.Bundle} {X : B.Cut} {Y : C.Cut}

theorem code_prod (h : D.Code B X) (k : D.Code C Y) :
    D.Code (B ×ᵦ C) (X.prod Y) :=
  let n := h.neutral.prod k.neutral
  (h.comap (B.fst C) n).inf (k.comap (B.snd C) n)

theorem tr_prod (h : D.Code B X) (k : D.Code C Y) (z) :
    D.tr (B ×ᵦ C) (X.prod Y) z = (D.tr B X z).prod (D.tr C Y z) := by
  have n := h.neutral.prod k.neutral
  exact (D.tr_inf (h.comap (B.fst C) n) (k.comap (B.snd C) n) z).trans
    (congrArg₂ (· ⊓ ·) (D.tr_comap (B.fst C) h n z) (D.tr_comap (B.snd C) k n z))

variable {D}

theorem Code.prod (h : D.Code B X) (k : D.Code C Y) :
    D.Code (B ×ᵦ C) (X.prod Y) := D.code_prod h k

end

open AC

variable {ι : Type} [Finite ι] {E : ι → D.A.Bundle} {X : ∀ j, (E j).Cut}

theorem code_pi (h : ∀ j, D.Code (E j) (X j)) :
    D.Code (Bundle.pi E) (Cut.pi X) := by
  have n := Bundle.Neutral.pi fun j => (h j).neutral
  let := Fintype.ofFinite ι
  rw [Cut.pi_eq_inf]
  exact D.code_finset_inf n (fun j _ => (h j).comap (Bundle.eval E j) n)

theorem tr_pi (h : ∀ j, D.Code (E j) (X j)) (z) :
    D.tr (Bundle.pi E) (Cut.pi X) z = Cut.pi fun j => D.tr (E j) (X j) z := by
  have n := Bundle.Neutral.pi fun j => (h j).neutral
  let := Fintype.ofFinite ι
  rw [Cut.pi_eq_inf, Cut.pi_eq_inf, D.tr_finset_inf n]
  · exact congrArg Finset.univ.inf (funext fun j => D.tr_comap (Bundle.eval E j) (h j) n z)
  · exact fun j _ => (h j).comap (Bundle.eval E j) n

variable {D}

theorem Code.pi (h : ∀ j, D.Code (E j) (X j)) :
    D.Code (Bundle.pi E) (Cut.pi X) := D.code_pi h

end OAI.NumberTheory.BSD.Deck

namespace OAI.NumberTheory.BSD.Deck
open AC

variable {G : PhaseGroup} {D : Deck G}
variable {I : Type} {u : Ultrafilter I} {r : BareRate u} {f : Facet}

variable {B C : I → D.A.Bundle}

section
variable {ι : Type*} {s : Finset ι}
variable {U : ι → ∀ i, f.Param G → (B i).Cut}

theorem Sync.finset_inf (hb : D.SyncBase r f B) (h : ∀ j ∈ s, D.Sync r f B (U j)) :
    D.Sync r f B (fun i z => s.inf (fun j => U j i z)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb.top
  | @insert j s _ ih =>
    rw [Finset.forall_mem_insert] at h
    simpa using h.1.inf (ih h.2)

theorem Sync.finset_sup (hb : D.SyncBase r f B) (h : ∀ j ∈ s, D.Sync r f B (U j)) :
    D.Sync r f B (fun i z => s.sup (fun j => U j i z)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb.bot
  | @insert j s _ ih =>
    rw [Finset.forall_mem_insert] at h
    simpa using h.1.sup (ih h.2)

end

theorem SyncBase.prod (h : D.SyncBase r f B) (g : D.SyncBase r f C) :
    D.SyncBase r f (fun i => B i ×ᵦ C i) where
  neutral i := (h.neutral i).prod (g.neutral i)
  bound hf := by simpa using (h.bound hf).add (g.bound hf)

theorem Sync.prod {U : ∀ i, f.Param G → (B i).Cut} {V : ∀ i, f.Param G → (C i).Cut}
    (h : D.Sync r f B U) (g : D.Sync r f C V) :
    D.Sync r f (fun i => B i ×ᵦ C i) (fun i z => (U i z).prod (V i z)) :=
  let t := h.base.prod g.base
  (h.comap t (fun i => (B i).fst (C i))).inf (g.comap t (fun i => (B i).snd (C i)))

variable {ι : Type} [Finite ι] {E : ι → I → D.A.Bundle}

theorem SyncBase.pi (h : ∀ j, D.SyncBase r f (E j)) :
    D.SyncBase r f (fun i => Bundle.pi fun j => E j i) where
  neutral i := .pi fun j => (h j).neutral i
  bound hf := by
    let := Fintype.ofFinite ι
    simp only [Bundle.rank_pi]
    exact BareRate.Bounded.sum fun j _ => (h j).bound hf

theorem Sync.pi {U : ∀ j i, f.Param G → (E j i).Cut}
    (h : ∀ j, D.Sync r f (E j) (U j)) :
    D.Sync r f (fun i => Bundle.pi fun j => E j i)
      (fun i z => Cut.pi fun j => U j i z) := by
  let := Fintype.ofFinite ι
  have g := SyncBase.pi fun j => (h j).base
  exact (Sync.finset_inf (s := Finset.univ) g (fun j _ =>
    (h j).comap g (fun i => Bundle.eval _ j))).congr fun i z =>
      (Cut.pi_eq_inf (fun j => U j i z)).symm

variable {X Y : I → f.Param G → D.A.Bundle}
variable {P : ∀ i z, (B i).Pose (X i z)} {Q : ∀ i z, (C i).Pose (Y i z)}

theorem SyncPose.prod (h : D.SyncPose r f P) (k : D.SyncPose r f Q) :
    D.SyncPose r f (fun i z => (P i z).prod (Q i z)) where
  lo := (h.lo.prod k.lo).congr fun _ _ => (Bundle.Pose.prod_lo ..).symm
  hi := (h.hi.prod k.hi).congr fun _ _ => (Bundle.Pose.prod_hi ..).symm

theorem SyncPre.prod {U V} (h : D.SyncPre r f P U) (k : D.SyncPre r f Q V) :
    D.SyncPre r f (fun i z => (P i z).prod (Q i z)) (fun i z => (U i z).prod (V i z)) :=
  (h.sync.prod k.sync).congr fun _ _ => (Bundle.Pose.pre_prod ..).symm

variable {Z : ι → I → f.Param G → D.A.Bundle} {R : ∀ j i z, (E j i).Pose (Z j i z)}

theorem SyncPose.pi (h : ∀ j, D.SyncPose r f (R j)) :
    D.SyncPose r f (fun i z => Bundle.Pose.pi fun j => R j i z) where
  lo := (Sync.pi fun j => (h j).lo).congr fun _ _ => (Bundle.Pose.pi_lo ..).symm
  hi := (Sync.pi fun j => (h j).hi).congr fun _ _ => (Bundle.Pose.pi_hi ..).symm

theorem SyncPre.pi {U : ∀ j i z, (Z j i z).Cut}
    (h : ∀ j, D.SyncPre r f (R j) (U j)) :
    D.SyncPre r f (fun i z => Bundle.Pose.pi fun j => R j i z)
      (fun i z => Cut.pi fun j => U j i z) :=
  (Sync.pi fun j => (h j).sync).congr fun _ _ => (Bundle.Pose.pre_pi ..).symm

open HeckeWeil.AR

/-! ## Prices -/

theorem SyncPre.rot {U} (h : D.SyncPre r f P U) (a : I → f.Param G) :
    D.SyncPre r f (fun i z => P i (a i * z)) (fun i z => U i (a i * z)) :=
  h.sync.rot a

theorem SyncPre.good {U} (h : D.SyncPre r f P U) (i) (z) :
    (X i z).Good (U i z) :=
  ((P i z).good_pre _).mp (h.sync.good i z)

theorem Sync.len_eq {U} (h : D.Sync r f B U) (i) (z) :
    len (U i z) = len (U i 1) := by
  rw [← h.tr_base i z, D.len_tr (h.code ..)]

theorem Sync.price_eq {U} (h : D.Sync r f B U) (i) (z) :
    (B i).price (U i z) = (f.label z).freq * (B i).price (U i 1) := by
  rw [← h.tr_base i z, D.price_tr (h.code ..)]

theorem SyncPre.len_eq {U} (h : D.SyncPre r f P U) (hp : D.SyncPose r f P) (i) (z) :
    len (U i z) = len (U i 1) := by
  have e := h.sync.len_eq i z
  rw [Bundle.Pose.len_pre, Bundle.Pose.len_pre, hp.lo.len_eq i z] at e
  exact add_right_cancel e

theorem SyncPose.rank_eq (hp : D.SyncPose r f P) (i) (z) :
    (X i z).rank = (X i 1).rank :=
  hp.pre_top.len_eq hp i z

theorem SyncPre.price_eq {U} (h : D.SyncPre r f P U) (hp : D.SyncPose r f P) (i) (z) :
    (X i z).price (U i z) = (f.label z).freq * (X i 1).price (U i 1) := by
  have e := h.sync.price_eq i z
  rw [(P i z).price_pre (h.good ..), (P i 1).price_pre (h.good ..),
    hp.lo.price_eq i z, mul_add] at e
  exact add_left_cancel e

theorem SyncPose.mass_eq (hp : D.SyncPose r f P) (i) (z) :
    (X i z).mass = (f.label z).freq * (X i 1).mass := by
  simpa using hp.pre_top.price_eq hp i z

end OAI.NumberTheory.BSD.Deck
