module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Leaf
public import OAI.Geometry.Langlands.EF.Tile.Setup.Letter
import OAI.Geometry.Langlands.EF.Rewire.Repack

/-!
# The metadata lane synchronizes stamps along paths
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

abbrev Stamp (f : c.Fam) := c.Addr × c.PathTok f × c.PathJob f
abbrev Stamps := (f : c.Fam) → c.Col f → c.Addr → c.Stamp f

/-- Prediction of passport stamps given the permutation. -/
def prediction (σ : c.Perm) (τ : c.Tokens) (J : c.Jobs) : c.Stamps :=
  fun f j r =>
    let a := (c.rowAt σ τ f j).symm r
    (a, c.arcTokens σ τ (f,a), J (f,a))

lemma prediction_rowAt (σ τ J f j a) :
    c.prediction σ τ J f j (c.rowAt σ τ f j a) = (a, c.arcTokens σ τ (f,a), J (f,a)) := by
  unfold prediction
  rw [Equiv.symm_apply_apply]

/-- Extract the fields for local audit. -/
def stampsFields (S : c.Stamps) :=
  (fun z : c.Key => ((S z.1 0 z.2).1, (S z.1 0 z.2).2.2),
   fun f (i : c.Step f) a => (S f i.castSucc a).2.1 i)

def auditFields (τ : c.Tokens) (J : c.Jobs) :=
  (fun z : c.Key => (z.2, J z),
   fun f (i : c.Step f) a => τ (c.place (c.src τ f i) a))

def Audit (τ : c.Tokens) (J : c.Jobs) (S : c.Stamps) : Prop :=
  c.stampsFields S = c.auditFields τ J

lemma audit_prediction (σ τ J) : c.Audit τ J (c.prediction σ τ J) := by
  unfold Audit stampsFields auditFields
  refine Prod.ext rfl ?_
  funext f i a
  obtain ⟨a,rfl⟩ := (c.rowAt σ τ f i.castSucc).surjective a
  dsimp only
  rw [prediction_rowAt]; rfl

abbrev Record := (f : c.Fam) → c.Step f → Bool × c.Stamp f

def send (τ : c.Tokens) (S : c.Stamps) (a : c.Addr) : c.Record :=
  fun f i =>
    let X := c.src τ f i
    (X a, S f i.castSucc ((c.place X).symm a))

def recv (D : c.Layers) (S : c.Stamps) (a : c.Addr) : c.Record :=
  fun f i => (D f i a, S f i.succ ((c.place (D f i)).symm a))

theorem encode_exists :
    ∃ w : c.Record → c.Word, Rewire w ∧ Function.Injective w := by
  apply Rewire.exists_injective
  rw [width_bitVec]
  refine le_trans ?_ (Nat.mul_le_mul_right _ c.Vlarge)
  have h : width c.Record ≤ c.mon ⟨200,1,0,0,0⟩ := by tile_grade
  simpa [mon] using h

def encode := c.encode_exists.choose

lemma encode_rewire : Rewire c.encode := c.encode_exists.choose_spec.1

lemma encode_injective : Function.Injective c.encode := c.encode_exists.choose_spec.2

/-- Metadata lane. -/
def metadata (t : c.Addr → c.Addr) (τ : c.Tokens) (D : c.Layers) (S : c.Stamps) (a : c.Addr) :
    c.Letter :=
  ((true, c.encode (c.recv D S a)), (true, t a, c.encode (c.send τ S a)))

/-- Along each path the sender stamp agrees with the receiver stamp. -/
def Joined (σ : c.Perm) (τ : c.Tokens) (S : c.Stamps) : Prop :=
  ∀ f (i : c.Step f) a,
    S f i.castSucc (c.rowAt σ τ f i.castSucc a) = S f i.succ (c.rowAt σ τ f i.succ a)


lemma joined_iff (σ τ S) :
    c.Joined σ τ S ↔ ∀ f (i : c.Step f) a,
      S f i.castSucc ((c.place (c.src τ f i)).symm a) =
        S f i.succ ((c.place (c.dst σ τ f i)).symm (σ a)) := by
  unfold Joined
  apply forall_congr'; intro f; apply forall_congr'; intro i
  let e := (c.rowAt σ τ f i.castSucc).trans (c.place (c.src τ f i))
  apply e.forall_congr
  intro r
  have h : c.place (c.dst σ τ f i) (c.rowAt σ τ f i.succ r) = σ (e r) := c.dstArc σ τ f r i
  rw [← h, Equiv.symm_apply_apply]
  dsimp only [e, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]

lemma metadata_aligned (σ : c.Perm) (τ J) :
    c.Aligned (c.metadata σ τ (c.dst σ τ) (c.prediction σ τ J)) := by
  refine ⟨σ, fun a => Prod.ext rfl (Prod.ext rfl (congrArg c.encode ?_))⟩
  have h : c.Joined σ τ (c.prediction σ τ J) :=
    fun f i a => by rw [prediction_rowAt, prediction_rowAt]
  funext f i
  exact Prod.ext (c.dst_tag σ τ f i a).symm ((c.joined_iff ..).mp h f i a)

lemma metadata_bij {t τ D S} (h : c.Coherent (c.metadata t τ D S)) : Function.Bijective t :=
  Finite.injective_iff_bijective.mp (fun x y eq => h.inj x y rfl rfl eq)


lemma stamps_eq {σ : c.Perm} {τ J D S} (h : c.Coherent (c.metadata σ τ D S))
    (ha : c.Audit τ J S) :
    D = c.dst σ τ ∧ S = c.prediction σ τ J := by
  have eq (f i a) : c.send τ S a f i = c.recv D S (σ a) f i :=
    congrFun (congrFun (c.encode_injective (h.message a rfl)) f) i
  have hd : D = c.dst σ τ := by
    funext f i b
    obtain ⟨a,rfl⟩ := σ.surjective b
    rw [dst_tag]
    exact congrArg Prod.fst (eq f i a).symm
  subst D
  have hj : c.Joined σ τ S := (c.joined_iff ..).mpr fun f i a =>
    congrArg Prod.snd (eq f i a)
  refine ⟨rfl,?_⟩
  funext f j r
  obtain ⟨a,rfl⟩ := (c.rowAt σ τ f j).surjective r
  have same (col) : S f col (c.rowAt σ τ f col a) = S f 0 a := by
    induction col using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hj f i a).symm.trans ih
  have e : ((S f 0 a).1, (S f 0 a).2.2) = (a,J (f,a)) :=
    congrFun (congrArg Prod.fst ha) (f,a)
  rw [same, prediction_rowAt]
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  refine Prod.ext e₁ (Prod.ext ?_ e₂)
  funext i
  rw [← same i.castSucc]
  exact congrFun (congrFun (congrFun (congrArg Prod.snd ha) f) i)
    (c.rowAt σ τ f i.castSucc a)

end OAI.Geometry.Langlands.EF.Tile.Setup
