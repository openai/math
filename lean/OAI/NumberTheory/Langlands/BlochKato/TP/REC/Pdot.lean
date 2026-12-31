module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Classify
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Dot

/-!
# Dot-fixed ports
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio Fabric.Op

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)} (p : F.Spin)
  {k l : Set (HD I K)} {d e z : ℕ → HD I K} {r s t : HD I K} {C : AddSubmonoid (HD I K)}

def Plain (u : Port F J k d) : Prop :=
  ∀ n j, u.val n j ∈ p.dot k (d n) 1

def clip : Port F J k d →ₗ[R] Port F J k d where
  toFun u := ⟨fun n j => (p.act I.e k _).H 1 (u.val n j), fun _ _ h j =>
    (p.dots_up _ h 1 _).symm.trans (congrArg _ (u.property h j))⟩
  map_add' u v := Subtype.ext (funext fun n => funext fun j =>
    map_add ((p.act I.e k _).H 1) (u.val n j) (v.val n j))
  map_smul' r u := Subtype.ext (funext fun n => funext fun j =>
    map_smul ((p.act I.e k _).H 1) r (u.val n j))

lemma plain_iff {u : Port F J k d} : Plain p u ↔ clip p u = u :=
  ⟨fun h => Subtype.ext (funext fun n => funext (h n)),
    fun h n j => congrArg (fun x : Port F J k d => x.val n j) h⟩

lemma clip_restrict (h : F.Covers k l) (u : Port F J k d) :
    clip p (restrict h u) = restrict h (clip p u) :=
  Subtype.ext (funext fun _ => funext fun _ => p.dots_to _ _ _)

lemma clip_grow (h : Climb d e) (u : Port F J k d) :
    clip p (grow h u) = grow h (clip p u) :=
  Subtype.ext (funext fun n => funext fun _ => p.dots_up _ (h.le n) _ _)

variable {p}

namespace Plain

lemma restrict {u : Port F J k d} (h : Plain p u) (e : F.Covers k l) :
    Plain p (restrict e u) := by
  rw [plain_iff, clip_restrict, (plain_iff _).mp h]

lemma of_inc {u : Port F J ∅ d} (h : Plain p (inc F k u))
    (inj : Function.Injective (inc F k : Port F J ∅ d →ₗ[R] _)) : Plain p u :=
  (plain_iff _).mpr (inj ((clip_restrict _ _ _).symm.trans ((plain_iff _).mp h)))

lemma grow {u : Port F J k d} (h : Plain p u) (e' : Climb d e) :
    Plain p (grow e' u) := by
  rw [plain_iff, clip_grow, (plain_iff _).mp h]

end Plain

lemma plain_split {a : Climb d z} {b : Climb e z}
    {u : Port F J k d} {v : Port F J k e}
    (inj : Function.Injective ((grow (F := F) (J := J) (K := k) a).coprod (grow b)))
    (h : Plain p (grow a u + grow b v)) : Plain p u ∧ Plain p v := by
  rw [plain_iff, map_add, clip_grow, clip_grow] at h
  rw [plain_iff, plain_iff]
  have h' : (clip p u, clip p v) = (u,v) := inj h
  exact Prod.mk.inj h'

lemma stirs_less (f : F.Op F k s) (q : s ≤ t) (monic : F.Monic k (t-s))
    (h : (f.pay q).Stirs p p I.e) : f.Stirs p p I.e := by
  intro a b pay _ _ x
  apply monic.inj_add b
  rw [← p.act_up _ .e .e .e, f.post_apply, f.post_apply]
  have pay' : a+t ≤ b + (t-s) := by
    simpa [add_assoc] using add_le_add_left pay (t-s)
  exact h pay' .e .e x

lemma Same.stirs (strong : Strong C F k)
    {f : Mat F J k r} {g : Mat F J k s}
    (h : Same C f g) (st : ∀ i j, (f i j).Stirs p p I.e) (i j) :
    (g i j).Stirs p p I.e := by
  obtain ⟨a,m,n,_,t,e⟩ := h
  apply stirs_less _ n (strong _ t (sub_nonneg.mpr n))
  change (mpay g n i j).Stirs ..
  rw [← e]
  exact (st i j).pay m

variable [Fintype J] {f : Mat F J k r}

lemma Step.plain (strong : Strong C F k)
    (st : ∀ i j, (f i j).Stirs p p I.e)
    {u : Port F J k d} {v : Port F J k e} (h : Step C f u v) (hu : Plain p u) :
    Plain p v := by
  intro m i
  obtain ⟨n,_,g,q,s,E⟩ := h m
  rw [← E, mh_apply]
  exact Submodule.sum_mem _ (fun j _ => ((s.stirs strong st i j).dots q _).maps (hu n j))

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
