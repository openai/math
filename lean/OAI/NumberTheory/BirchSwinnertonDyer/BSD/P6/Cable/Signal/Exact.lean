module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal.Ports
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Rack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal.Store

/-!
# Exactness in the static port

Forward splittings, chosen compatible with reindexing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P4 Wide SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I V : Type} {R : Type*} [Ring R] {W : C}


namespace Signal
variable [CostLinear ℝ C] [Nontrivial V]
variable [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)]

lemma rack_exists (s : Signal V R W) : Nonempty (Mechanism.Rack s.box.plus) := by
  exact s.rack_impl

/-- Internal: pointwise splitting data. -/
def rack (s : Signal V R W) : Mechanism.Rack s.box.plus := Classical.choice s.rack_exists

namespace Ready

variable {s : Signal V R W} {b : PBase W I} {X Y Z : I → Oval V R}
variable {f : ∀ i, (X i).wide ⟶ (Y i).wide}
variable (hx : s.Ready b X) (hy : s.Ready b Y) (hz : s.Ready b Z)
variable {J : Type} {b' : PBase W J} {r : J → I}

section SES

variable {g : ∀ i, (Y i).wide ⟶ (Z i).wide} {a c : ℝ}
variable (hf : s.ReadyMap b a f) (hg : s.ReadyMap b c g)
variable {e : ∀ i, ESES (f i) (g i)}

/-- Chosen splitting induced by exactness on wide sections. -/
def splitESES (he : s.GoodESES b e) : Splitting (hx.mapY hy hf) (hy.mapY hz hg) :=
  (s.rack.valid hx hy hz hf hg he).split (hx.mapY_static hy hf) (hy.mapY_static hz hg)

variable (he : s.GoodESES b e)

lemma splitESES_static_r : (hx.splitESES hy hz hf hg he).r.Static := rfl
lemma splitESES_static_s : (hx.splitESES hy hz hf hg he).s.Static := rfl

lemma splitESES_forward_r : Forward (hx.splitESES hy hz hf hg he).r :=
  (s.rack.valid hx hy hz hf hg he).back.decay

lemma splitESES_forward_s : Forward (hx.splitESES hy hz hf hg he).s :=
  (s.rack.valid hx hy hz hf hg he).section_.decay

lemma reindex_splitESES_r (hr : b.CanReindex b' r) :
    (PCat.reindex hr).map (hx.splitESES hy hz hf hg he).r =
      ((hx.reindex hr).splitESES (hy.reindex hr) (hz.reindex hr)
        (hf.reindex hr) (hg.reindex hr) (he.reindex hr)).r := rfl

lemma reindex_splitESES_s (hr : b.CanReindex b' r) :
    (PCat.reindex hr).map (hx.splitESES hy hz hf hg he).s =
      ((hx.reindex hr).splitESES (hy.reindex hr) (hz.reindex hr)
        (hf.reindex hr) (hg.reindex hr) (he.reindex hr)).s := rfl

end SES

end Ready
end Signal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
