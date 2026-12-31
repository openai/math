module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Spoke
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

/-!
# Exact glow of transmitted families
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Spoke
open BT _root_.Filter Topology EN

variable {I J Z : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {K : LabelKit} {G : Geo K} {R : Room.{0} G} {A : Lab K} {H : Hub R U}
variable (D : Spoke H V) (l : I → Z) (r : J → Z)

def Shows (f : Z → R.base A) : Prop :=
  ∃ p, H.Has p ∧ R.rep (fun i => f (l i)) p ∧ R.rep (fun j => f (r j)) (D.sp p)

private lemma rank {p : R.air U A} (hp : H.Has p) : rk (D.sp p) = rk p := by
  have e := (D.drift A).mass hp hub_zero
  rw [D.zero] at e
  have zero (I : Type) (U : Ultrafilter I) : rk (0 : R.air U A) = rk (0 : R.base A) :=
    tendsto_nhds_unique ((Mist.mist U _).tendsto_rk (Mist.mist ..).rep_zero) tendsto_const_nhds
  rwa [zero,zero, sub_left_inj] at e

lemma tint : Tint (0 : R.base A) (D.Shows l r) where
  base := ⟨0,hub_zero,Limit.Strong.zero _, by rw [D.zero]; exact Limit.Strong.zero _⟩
  shift := by
    rintro f ⟨p,hp,x,y⟩ t
    exact ⟨_,(H.zone A).shifted hp t,x.shift t,by rw [(D.drift A).move hp]; exact y.shift t⟩
  join := by
    rintro f g ⟨p,hp,x,y⟩ ⟨q,hq,w,z⟩ c
    have h := (H.zone A).sup hp hq
    refine ⟨_,h,x.sup w,?_⟩
    suffices D.sp p ⊔ D.sp q = D.sp (p ⊔ q) by rw [← this]; exact y.sup z
    refine eq_of_le_of_rk_ge (sup_le ((D.drift A).mono hp h le_sup_left)
      ((D.drift A).mono hq h le_sup_right)) ?_
    obtain ⟨i,_⟩ := (eventually_true (f := U.toFilter)).exists
    rw [D.rank h]
    apply le_of_eq
    calc
      _ = rk (f (l i) ⊔ g (l i)) :=
        tendsto_nhds_unique ((Mist.mist ..).tendsto_rk (x.sup w).rep)
          (tendsto_const_nhds.congr (fun _ => c ..))
      _ = _ := (tendsto_nhds_unique ((Mist.mist ..).tendsto_rk (y.sup z).rep)
          (tendsto_const_nhds.congr (fun _ => c ..))).symm

variable {l r D}

private lemma close {q : R.air U A} {x : I → State G A}
    {f : I → R.base A} {ε : ℝ}
    (h : R.rep f q) (b : ∀ i, d₂ (f i) (R.draw (x i)) ≤ ε) :
    Light U x ∧ dist (R.send U x) q ≤ ε := by
  have f' : Light U f := h.tame.bounded
  have cost : ∀ᶠ i in U, dist (R.draw (x i)) (f i) ≤ ε :=
    .of_forall fun i => by rw [dist_comm, dist_eq_d₂]; exact b i
  have l : Light U x := by
    obtain ⟨M,hM⟩ := f'.near ε cost
    exact ⟨M,hM.mono fun i hi => by
      rw [← (R.coat _).isometry.dist_eq, (R.coat _).zero]; exact hi⟩
  exact ⟨l, le_of_tendsto (((R.coat A).strong l).tendsto_dist h) cost⟩

lemma sends [AptAPI.{0}] {x : Z → State G A}
    (h : Shines (D.Shows l r) (fun z => R.draw (x z))) :
    D.bridge.Sends (fun i => x (l i)) (fun j => x (r j)) := by
  have step (ε : ℝ) (he : 0 < ε) :
      Light U (x ∘ l) ∧ Light V (x ∘ r) ∧ ∃ p, H.Has p ∧
        dist (R.send U (x ∘ l)) p ≤ ε ∧ dist (R.send V (x ∘ r)) (D.sp p) ≤ ε := by
    obtain ⟨f,⟨p,hp,a,b⟩,c⟩ := h ε he
    obtain ⟨ll,cl⟩ := close (x:=x ∘ l) a (fun i => c _)
    obtain ⟨lr,cr⟩ := close (x:=x ∘ r) b (fun j => c _)
    exact ⟨ll,lr,p,hp,cl,cr⟩
  refine ⟨⟨(step _ one_pos).1,?_⟩,(step _ one_pos).2.1,?_⟩
  · refine (H.closed A).closure_subset (Metric.mem_closure_iff.mpr (fun ε he => ?_))
    obtain ⟨p,hp,c,_⟩ := (step _ (half_pos he)).2.2
    exact ⟨p,hp,c.trans_lt (half_lt_self he)⟩
  · rw [D.cost]
    refine le_antisymm (le_of_forall_pos_le_add (fun ε he => ?_)) dist_nonneg
    obtain ⟨p,_,a,b⟩ := (step _ (half_pos he)).2.2
    exact (dist_triangle _ (D.sp p) _).trans <|
      (add_le_add ((D.short ..).trans a) ((dist_comm ..).le.trans b)).trans (by linarith)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Spoke
