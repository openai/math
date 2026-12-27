module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Readable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Select

/-!
# From per-frame readings to joint sampling

Match the limiting probe volumes across packets. These limits determine centered
midpoint distances, so agreement of the readings yields agreement of the
experiment distances (Ad H.9).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

open Flat H _root_.Filter Filter Topology
open scoped Classical

namespace Scene

variable {ι : Type*} {p : Place} {S : Scene ι}

lemma good {P : ℕ → Panel p} (h : S.InBudget P) (t : Term) :
    S.Good (S.query P t) where
  reads := by
    obtain ⟨C,hC,h⟩ := h
    obtain ⟨D,hD,rd⟩ := readable p ι C hC t
    refine ⟨D,hD,?_⟩
    filter_upwards [S.valid,h] with n hv hp
    exact rd _ hv _ hp
  converges a i ha :=
    let ⟨_,q,_⟩ := h.predict ha
    ⟨_,q t⟩

lemma sample (S : Scene ι) {J : Type*} [Countable J] (E : J → ℕ → Experiment)
    (h : ∀ j, S.Bonds p (E j)) :
    ∃ a : ι → ℕ → Draw p, (∀ i, S.On (a i) i) ∧
      ∀ j, ∃ v, ∀ i, S.Goes (fun n => (E j n).measure (a i n)) v := by
  cases isEmpty_or_nonempty ι
  · exact ⟨isEmptyElim, isEmptyElim,fun _ => ⟨0,isEmptyElim⟩⟩
  have : Nonempty (Draw p) := by
    obtain ⟨_,ok⟩ := exists_archGood Base
    obtain ⟨d,_⟩ := (S.frame 0).exists_match ok p Classical.ofNonempty
    exact ⟨d⟩
  let P j n := (E j n).panel p
  have b (j) : S.InBudget (P j) := (h j).panel
  obtain ⟨a,on,sync⟩ := S.select
    (fun i : J × Term => S.query (P i.1) i.2)
    (fun i => good (b i.1) _)
  refine ⟨a,on,fun j => ?_⟩
  choose v hv using fun t => sync (j,t)
  apply (h j).transfer a (c := Term.predict v)
  intro i
  obtain ⟨w,q,c⟩ := (b j).predict (on i)
  have : v = w := funext fun t => tendsto_nhds_unique (hv t i) (q t)
  rw [this]
  exact c

end Scene

universe u v

theorem assemble : CanSample.{u,v} := by
  intro p U top K ρ d M R ι S hr hs ne val small J _ E h
  let F n : Frame ι :=
    ⟨K n,S n,ρ n,d n,M n,R n,hr n,ne n,hs n⟩
  have hv : ∀ᶠ n in U, (F n).Valid := by
    filter_upwards [val] with n hn
    exact ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2⟩
  let A : Scene ι := ⟨U,top,F,hv,small⟩
  exact A.sample E h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
