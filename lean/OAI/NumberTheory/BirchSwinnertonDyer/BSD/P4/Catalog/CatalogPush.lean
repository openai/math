module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.Plain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Push

/-! # Sensor compatibility of catalog comparisons -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Log

attribute [local instance] Vec.pushId

namespace Catalog

variable {R : Realization} [R.World]
variable {M : ModelPlan} {n : ℕ∞} (A : Catalog R M n)
variable {α β I J K : Type} [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {b : Budget α} {c : Budget β} {B : α → AxBlock ℝ I} {w : α → Wrd I}

lemma red (hw : M.OK n b B w) (s : Sonde R b B) {m : ℕ} (hm : m ≤ s.n) :
    (A.scan hw).Red s hm (s.sense.red hm (w s.i)) :=
  ⟨A.red_test hw s hm⟩

lemma push_reindex (hw : M.OK n b B w) (r : β → α) (le : (b.comp r).LinLe c)
    (s : Sonde R c (fun i => B (r i))) :
    (A.scan hw).Push (A.scan (hw.reindex r le)) (A.reindex hw r le)
      (s.atIndex (r s.i)) s (.id _) where
  rays := Twist.reindexMap_rays _ _
  rays' := .id _
  pt x := (A.reindex_test hw r le s x).trans (Txn.pt_id _).symm

lemma push_grow (hw : M.OK n b B w) (r : β → α) (le : (b.comp r).LinLe c) (e : I ↪ J)
    {D : β → AxBlock ℝ J} (h : ∀ i, (B (r i)).Sub e (D i)) (hD : ∀ i, M.Allows (D i))
    (s : Sonde R c D) :
    (A.scan hw).Push (A.scan ((hw.reindex r le).reaxis hD (fun _ => e)))
      (A.grow hw r le e h hD)
      (s.atIndex (r s.i)) s
      ((s.atIndex (r s.i) : Sonde R b B).sense.grow e ((h s.i).map phy) (w (r s.i))) where
  rays := (Twist.reindexMap_rays _ _).trans (Twist.inflateMap_rays _ _ _)
  rays' := LegTwist.inflateTMap_rays _ _ _
  pt := A.grow_test hw r le e h hD s

lemma push_inflate (hw : M.OK n b B w) (e : I ↪ J)
    {D : α → AxBlock ℝ J} (h : ∀ i, (B i).Sub e (D i)) (hD : ∀ i, M.Allows (D i))
    (s : Sonde R b D) :
    (A.scan hw).Push (A.scan (hw.reaxis hD (fun _ => e))) (A.inflate hw e h hD)
      (s.atIndex s.i) s
      ((s.atIndex s.i : Sonde R b B).sense.grow e ((h s.i).map phy) (w s.i)) :=
  A.push_grow hw id (.refl b) e h hD s

lemma push_scalar (b : Budget α) (hB : ∀ i, M.Allows (B i)) (s : Sonde R b B) :
    (Plain.scan R b B).Push (A.scan (.one b hB)) (.ofIso (A.scalar b hB)) s s (.id _) where
  rays := .id _
  rays' := .id _
  pt x := (A.scalar_test b hB s x).trans (Txn.pt_id _).symm

variable {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K} {v : α → Wrd J}

lemma stacks_stack (hw : M.OK n b B w) (hv : M.OK n b C v)
    (e : I ↪ K) (f : J ↪ K) (h : ∀ i, (B i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (B i).s (C i).s)
    (hp : M.OK n b D (fun i => (w i).reaxis e * (v i).reaxis f))
    (s : Sonde R b D) :
    (A.scan hw).Stacks (A.scan hv) (A.scan hp) (A.stack hw hv e f h k hd hp)
      (s.atIndex s.i) (s.atIndex s.i) s
      ((s.atIndex s.i : Sonde R b B).sense.stack e f ((h s.i).map phy) ((k s.i).map phy)
        (AxBlock.disjoint_map phy (hd s.i)) (w s.i) (v s.i)) where
  rays_left := Twist.joinMap_left_rays _ _ _ _
  rays_right := Twist.joinMap_right_rays _ _ _ _
  rays_left' := LegTwist.joinMap_left_rays _ _ _ _
  rays_right' := LegTwist.joinMap_right_rays _ _ _ _
  pt := A.stack_test hw hv e f h k hd hp s

end Catalog
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
