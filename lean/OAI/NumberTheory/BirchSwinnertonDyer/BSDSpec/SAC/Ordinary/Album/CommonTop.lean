module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Album.OnCanvas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.JetLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Level

/-! Comparison in a common top profile; eventual literal length prescription. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD

namespace Ordinary.Album

open Filter _root_.CategoryTheory CategoryTheory P2.Synthetic

attribute [local instance 2000] Preorder.smallCategory

variable (M : Ordinary.Album) {I D : Type} {s : I → Slot}
  (hd : Pairwise fun i j => ¬ (s i).Same (s j))
variable {u : P2.Factorial} (J : P2.Joint u)

include hd

def gallery : Gallery I where
  s := ⟨fun i => M.slot (s i), fun i j he => by
    by_contra ne
    exact hd ne ((M.exact _ _).mp he)⟩
  geom i := (M.page (s i)).geom

attribute [local instance_reducible] Pencil.Encoding.ticket gallery wire

lemma marks (p : Pole) (m : Marker s) (t) :
    Ordinary.marks (jets J M) p m t =
      (J.marks (M.gallery hd).s (poles p) (M.see s m)).level t := by
  rcases m with d|⟨i,x⟩
  · rw [Ordinary.marks,lower_eq,see,P2.Joint.marks,
      P2.Wire.mark_pin _ _ _ _ (valid d).1,(J.standard.below _).depth_level (valid d).2]
  · rfl


@[instance_reducible] def cut (c : Condition s) : (M.gallery hd).Cut where
  p := poles c.p.val
  pin := (poles_pin _).mpr c.p.prop
  e := M.send s c.e
  b := .ge c.t

variable {p : Pole}

lemma jointCut (c : Condition s) (z : Pole) (h : c.p.val ≤ p) :
    Ordinary.cut p (jets J M) z c h =
      (M.cut hd c).joint J (poles z) (p := poles p) (poles_mono h) := by
  have em := funext fun m => funext (M.marks hd J (c.p.val+z) m)
  change Subobject.push (inc (wire J.W) (add_le_add_left h z))
    (c.e.weak (Ordinary.marks (jets J M) _) c.t) = _
  rw [em,Expr.weak_level,← P2.Term.eval_rename]
  rfl

variable [Fintype I] {E : P2.Level} {c : Condition s}

open P2.Count P2.CountCat Classical


omit hd in
private lemma in_push_eval {C : P2.Canvas} {P : I → P2.Pencil} [∀ i, (P i).IsArith]
    {a : I → ℚ} {q p : P2.Pole} (hq : q.Valid C.F) (hp : p.Valid C.F) (h : q ≤ p)
    {e : P2.Term (P2.Marker P)} (he : ∀ m ∈ e.vars, m.AtLevel C.F) (t)
    {L : Index} {x : P2.Count.Lists L (P2.Canvas.Box P a)} (hx : BB (C.scale I) C.F p x) :
    In (C.read P a p L x) (((e.eval (C.mark P a q)).level t).push
      (roomIncl (C.coords P a) C.F q p)) ↔
      ∃ y, cost (C.scale I) (x-y) = 0 ∧ BB (C.scale I) C.F q y ∧
        C.level P a q L e t y := by
  rw [in_push]
  constructor
  · rintro ⟨y,hy,heq⟩
    obtain ⟨y,hb,rfl⟩ := P2.Canvas.read_surj hq y
    exact ⟨y,(P2.Canvas.read_eq hp hx (hb.mono h)).mp
      (heq.symm.trans (roomIncl_read hq hp h hb)),hb,(P2.Canvas.in_eval hq hb he t).mp hy⟩
  · rintro ⟨y,hy,hb,hl⟩
    exact ⟨_,(P2.Canvas.in_eval hq hb he t).mpr hl,
      (roomIncl_read hq hp h hb).trans ((P2.Canvas.read_eq hp hx (hb.mono h)).mpr hy).symm⟩


lemma in_cut (hp : (poles p).Valid E) (hc : (M.cut hd c).Over E)
    (h : c.p.val ≤ p) {L : Index} {a : Lists (M.split s) L}
    (ha : BB (scale s u E) E (poles p) (M.write s a)) :
    In ((canvas s u E).read (M.models s) (apertures s) (poles p) L (M.write s a))
      ((M.cut hd c).ordinary u E (poles p)) ↔
      ∃ b, rate u.u (work E) (M.split s) (a-b) = 0 ∧
        BoundedAt u.u (work E) (M.split s) c.p.val b ∧
        weak u.u (work E) (M.split s) c.p.val c.e c.t b := by
  let : ∀ i, (M.models s i).IsArith := (M.gallery hd).arith
  refine (in_push_eval (C := canvas s u E) (P := M.models s) (e := M.send s c.e)
    (q := poles c.p.val) (a := apertures s) hc.1 hp (poles_mono h) hc.2 c.t
    (L := L) (x := M.write s a) ha).trans ?_
  rw [(M.write s).surjective.exists]
  refine exists_congr fun b => ?_
  rw [M.level,← map_sub]
  exact and_congr (by rw [M.cost_write]) (and_congr (M.bounded ..) Iff.rfl)

lemma in_all (hp : (poles p).Valid E) (c : D → Condition s)
    (hc : ∀ i, (M.cut hd (c i)).Over E) (h : ∀ i, (c i).p.val ≤ p)
    {L : Index} {a : Lists (M.split s) L} (ha : BB (scale s u E) E (poles p) (M.write s a)) :
    In ((canvas s u E).read (M.models s) (apertures s) (poles p) L (M.write s a))
      (⨅ i, (M.cut hd (c i)).ordinary u E (poles p)) ↔
      Good u.u (work E) (M.split s) p c a := by
  rw [Good,and_iff_right ((M.bounded ..).mp ha),in_iInf]
  exact forall_congr' fun i => M.in_cut hd hp (hc i) (h i) ha


lemma maximum (u : P2.Factorial) (hp : (poles p).Valid E) (c : D → Condition s)
    (hc : ∀ i, (M.cut hd (c i)).Over E) (h : ∀ i, (c i).p.val ≤ p) :
    IsGreatest (rates u.u (work E) (M.split s) p c)
      (ENNReal.ofReal (SharedCat.size (⨅ i, (M.cut hd (c i)).ordinary u E (poles p)))) := by
  let S : Subobject ((canvas s u E).obj (M.models s) (apertures s) (poles p)) :=
    ⨅ i, (M.cut hd (c i)).ordinary u E (poles p)
  constructor
  · obtain ⟨L,x,hx,he⟩ := exists_charge S
    obtain ⟨b,hb,rfl⟩ := P2.Canvas.read_surj hp x
    obtain ⟨a,rfl⟩ := (M.write s).surjective b
    exact ⟨L,inferInstance,a,
      ((P2.Canvas.charge_read hp hb).trans (M.cost_write ..)).symm.trans he,
      (M.in_all hd hp c hc h hb).mp hx⟩
  · rintro _ ⟨L,_,a,rfl,ha⟩
    have hb := (M.bounded ..).mpr ha.1
    exact le_trans (((P2.Canvas.charge_read (I := ⟨L⟩) hp hb).trans (M.cost_write ..)).ge)
      (((M.in_all hd hp c hc h (u := u) (L := ⟨L⟩) (a := a) hb).mpr ha).charge_le)


lemma eventually_greatest [Finite D] (hf : J.Full)
    (p : Profile) (c : D → Condition s) (h : ∀ i, (c i).p.val ≤ p.val)
    (z) (hz : weights.width z = 0) :
    ∀ᶠ E in atTop, IsGreatest (rates u.u (work E) (M.split s) p.val c)
      (ENNReal.ofReal (size
        (⨅ i, Ordinary.cut p.val (jets J M) z (c i) (h i)))) := by
  filter_upwards [(poles p.val).eventually_atLevel,
    eventually_all.mpr fun i => (M.cut hd (c i)).eventually_over] with E hp hc
  have hp : (poles p.val).Valid E := ⟨(poles_pin _).mpr p.prop,hp⟩
  simp_rw [M.jointCut hd J]
  have he := (ordinaryJets J hf).cross (M.gallery hd) E (d := poles z) hz hp
    (fun i => M.cut hd (c i)) hc (fun i => poles_mono (h i))
  have g := M.maximum hd u hp c hc h
  rw [← he] at g
  exact g

end Ordinary.Album
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
