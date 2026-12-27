module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show.Open
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.ZMT

/-! Independence of compactification; compact pushforward calculus. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Moon.Box.Show

variable {I : Type*} [Quiver I] {X Y Z W : Land} {p : Nat.Primes}
  {f : X ⟶ Y} {A B : Show I X}

def shr (A : Show I X) (f : X ⟶ Y) : Show I Y :=
  A.thenDo (K! f) (fun t => km f t)

lemma Sim.shr (h : A ≈₀ B) (f : X ⟶ Y) : A.shr f ≈₀ B.shr f :=
  h.thenDo _ _ (fun _ d => d.km _) (fun _ _ => inferInstance) (km_comp f)

lemma Good.shr (h : Good p A) (f : X ⟶ Y) : Good p (A.shr f) :=
  (h.lt _).rt _

lemma independence {j : X ⟶ Y} {k : X ⟶ Z} {q : Y ⟶ W} {r : Z ⟶ W}
    (v : W.Inv p) (hj : Op j) (hq : Proper q) (hk : Op k) (hr : Proper r)
    (w : j ≫ q = k ≫ r) (h : Good p A) :
    (A.lt hj.et).rt q ≈₀ (A.lt hk.et).rt r := by
  obtain ⟨D,i,a,b,hi,ha,hb,rfl,rfl,e⟩ := common_refinement hj hq hr w
  calc
    _ ≈₀ ((A.lt hi.et).rt a).rt q :=
      (refinement hi ha (pbc (v.pull q) ha) hj h).symm.rt _
    _ ≈₀ (A.lt hi.et).rt (a ≫ q) := rt_rt ..
    _ ≈₀ (A.lt hi.et).rt (b ≫ r) := by rw [e]
    _ ≈₀ ((A.lt hi.et).rt b).rt r := (rt_rt ..).symm
    _ ≈₀ _ := (refinement hi hb (pbc (v.pull r) hb) hk h).rt _

lemma formula {j : X ⟶ Y} {q : Y ⟶ Z}
    (v : Z.Inv p) (hj : Op j) (hq : Proper q)
    (h : Good p A) : A.shr (j ≫ q) ≈₀ (A.lt hj.et).rt q := by
  let d := kChoice (j ≫ q)
  exact independence v d.hj (d.hq (hq.compact.pre_op hj)) hj hq d.w h

lemma shr_proper (v : Y.Inv p) (hf : Proper f) (h : Good p A) :
    A.shr f ≈₀ A.rt f :=
  (formula v (.id _) hf h).trans ((lt_id A).rt _)

lemma shr_id (v : X.Inv p) (h : Good p A) :
    A.shr (𝟙 X) ≈₀ A :=
  (shr_proper v (.id _) h).trans (rt_id A)

lemma shr_et (v : Y.Inv p) (hf : Et f) (hs : SepMap f) (h : Good p A) :
    A.shr f ≈₀ A.lt hf := by
  obtain ⟨D,j,q,hj,hq,rfl⟩ := Land.open_finite hs hf.ft hf.lqf
  exact (formula v hj hq.proper h).trans (lt_rt_finite A hj.et hq hf)

lemma shr_over {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (v : Y.Inv p) (hf : Compact f) (sq : PB a b f g) (h : Good p A) :
    (A.shr f).over g ≈₀ (A.over a).shr b := by
  obtain ⟨D,j,q,hj,hq,rfl⟩ := hf
  obtain ⟨T,c,d,r⟩ := hq.ft.pb g
  obtain ⟨i,s,rfl⟩ := sq.factorVert r
  have hi := hj.bc s
  calc
    _ ≈₀ ((A.lt hj.et).rt q).over g := (formula v hj hq h).over _
    _ ≈₀ ((A.lt hj.et).over c).rt d := rt_over (pbc v hq) r (h.lt _)
    _ ≈₀ ((A.over a).lt hi.et).rt d := (lt_over A hj.et s).rt _
    _ ≈₀ _ := (formula (v.pull g) hi (hq.bc r) (h.over _)).symm

lemma shr_post_proper {g : Y ⟶ Z}
    (v : Z.Inv p) (hf : Compact f) (hg : Proper g) (h : Good p A) :
    A.shr (f ≫ g) ≈₀ (A.shr f).rt g := by
  obtain ⟨D,j,q,hj,hq,rfl⟩ := hf
  calc
    _ ≈₀ (A.lt hj.et).rt (q ≫ g) := formula v hj (hq.comp hg) h
    _ ≈₀ ((A.lt hj.et).rt q).rt g := (rt_rt ..).symm
    _ ≈₀ _ := (formula (v.pull g) hj hq h).symm.rt _

lemma shr_post_open {g : Y ⟶ Z}
    (v : Z.Inv p) (hg : Op g) (hfg : Compact (f ≫ g)) (h : Good p A) :
    A.shr (f ≫ g) ≈₀ (A.shr f).lt hg.et := by
  obtain ⟨D,j,q,hj,hq,w⟩ := hfg
  rw [← w]
  obtain ⟨T,i,b,hi,hb,rfl,e⟩ := exchange_open hj hq (pbc v hq) hg w h
  exact (formula v hj hq h).trans
    (e.trans ((formula (v.pull g) hi hb h).symm.lt _))

lemma shr_comp {g : Y ⟶ Z}
    (v : Z.Inv p) (hg : Compact g) (hfg : Compact (f ≫ g)) (h : Good p A) :
    A.shr (f ≫ g) ≈₀ (A.shr f).shr g := by
  obtain ⟨D,j,q,hj,hq,rfl⟩ := hg
  rw [← Category.assoc] at hfg
  have c := hfg.of_comp
  calc
    _ ≈₀ (A.shr (f ≫ j)).rt q := shr_post_proper v c hq h
    _ ≈₀ ((A.shr f).lt hj.et).rt q :=
      (shr_post_open (v.pull q) hj c h).rt _
    _ ≈₀ _ := (formula v hj hq (h.shr _)).symm

end BSD.Moon.Box.Show

end OAI.NumberTheory.BirchSwinnertonDyer
