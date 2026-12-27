module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Buoy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Trim

/-!
# Residue rows
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open MixedCat
variable {q r t : ℝ} {a b : Caps}

open Tide

private lemma ext_forms {C : Type*} [Category* C] [Preadditive C]
    {T : Tide (Place ℚ) C} {K}
    (A : T.Atlas) {F G : T.Form K} (h : q ≤ r)
    (eq : ∀ {a} (ha : (T.X q).High a), F.atE q ha = G.atE q ha)
    (w : ∀ {t a} (ha : (T.X t).High a), r ≤ t → 0 ≤ -a arch →
      F.atE t ha = G.atE t ha) :
    F = G := by
  ext s c hc
  let t := max r s
  let a := Finsupp.single (other arch) (max (T.X q).ceil (T.X t).ceil)
  have aq : (T.X q).High a := by rw [Data.High,deg_single]; exact le_max_left ..
  have at' : (T.X t).High a := by rw [Data.High,deg_single]; exact le_max_right ..
  have ea := w at' (le_max_left ..) (by simp [a,other_ne arch])
  let b := a ⊔ c
  have ab : a ≤ b := le_sup_left
  have cb : c ≤ b := le_sup_right
  have bq := aq.mono ab
  have bt := at'.mono ab
  suffices F.atE t bt = G.atE t bt by
    rw [← F.inc_atE s hc cb,← F.alpha_atE (le_max_right ..) _ bt,this,G.alpha_atE,G.inc_atE]
  let S := A.step (h.trans (le_max_left r s))
  have hz : T.alpha (h.trans (le_max_left ..)) bq bt ≫ (F.atE t bt - G.atE t bt) = 0 := by
    rw [Preadditive.comp_sub,F.alpha_atE,G.alpha_atE,eq,sub_self]

  obtain ⟨k,ek⟩ := (S.splits bq bt).ses.cokernel _ hz
  have hk : k = 0 := by
    have := (S.splits aq at').ses.epi
    rw [← cancel_epi (S.read.atE t at'),Limits.comp_zero,← S.read.inc_atE t at' ab,
        Category.assoc,ek,Preadditive.comp_sub,F.inc_atE,G.inc_atE,ea,sub_self]
  rw [← sub_eq_zero,← ek,hk,Limits.comp_zero]

namespace Chart

variable {X : Shore R} (A : X.Chart) (h : q ≤ r)

def Reads (f : X.skyB ⟶ A.skyK h) : Prop :=
  ∀ {t a} (ha : (X.X t).High a), X.opn ha ≫ f = A.look h ha

open Classical in
def row : X.skyB ⟶ A.skyK h :=
  if w : ∃ f, A.Reads h f then w.choose else 0

/-- Atlas has reading rows on the Betti stream. -/
structure Azure : Prop where
  read : ∀ {q r} (h : q ≤ r), A.Reads h (A.row h)

lemma row_eq {f} (p : A.Reads h f) : A.row h = f := by
  have w : ∃ f, A.Reads h f := ⟨_,p⟩
  rw [row,_root_.dite_eq_left w]
  exact opn_ext r fun ha _ => (w.choose_spec ha).trans (p ha).symm

lemma reads {f : X.skyB ⟶ A.skyK h}
    (e : ∀ {t a} (ha : (X.X t).High a), r ≤ t → 0 ≤ -a arch →
      X.opn ha ≫ f = A.look h ha) :
    A.Reads h (X.kill q ≫ f) := by
  have z : (X.skyL q).tailIncl 0 ≫ X.skyBeta q ≫ f = (X.skyL q).tailIncl 0 ≫ 0 := by
    refine flare_ext_tailIncl _ (fun {a} ha s => ?_)
    let b := raiseTo (X.X r).ceil a (other arch)
    have ab : a ≤ b := (raiseTo_bump ..).le
    have hb : (X.X r).High b := raiseTo_deg ..
    have sb : 0 ≤ -b arch := by
      rw [← (raiseTo_bump ..).away (other_ne arch).symm]
      simpa using s
    rw [Limits.comp_zero,← Category.assoc,← opn,← X.liftPole_opn ha ab,
      ← X.shunt_opn h (ha.mono ab) hb,Category.assoc,Category.assoc,e hb le_rfl sb,
      shunt_look,liftPole_look,look_lo]
  have zh : X.skyBeta q ≫ X.kill q ≫ f = 0 := by
    rw [X.beta_kill_assoc,post_tail (Above.late _ 0) z,Limits.comp_zero]
  have forms : X.opener.post (X.kill q ≫ f) = A.reader h := by
    refine ext_forms (A.push (low R)) h (fun ha => ?_) (fun ha l s => ?_)
    · change X.opn ha ≫ _ = A.look h ha
      rw [look_lo,opn,Category.assoc,zh,Limits.comp_zero]
    · change X.opn ha ≫ _ = A.look h ha
      rw [X.above_kill_assoc q (X.opn_above ha (by simpa using s))]
      exact e ha l s
  intro t a ha
  exact congrArg (fun F => F.atE _ ha) forms

variable {A}

namespace Azure

variable (d : A.Azure)
include d

@[reassoc] lemma opn_row (ha : (X.X t).High a) :
    X.opn ha ≫ A.row h = A.look h ha := d.read h ha

@[reassoc] lemma beta_row : X.skyBeta q ≫ A.row h = 0 :=
  flare_ext fun ha => by rw [← Category.assoc,← opn,d.opn_row,look_lo,Limits.comp_zero]

@[reassoc] lemma beta_row_of_le (l : t ≤ q) : X.skyBeta t ≫ A.row h = 0 :=
  flare_ext fun ha => by
    rw [← Category.assoc,← opn,d.opn_row,look,A.read_below h l,
        Functor.map_zero,Limits.comp_zero]


@[reassoc]
lemma board (t a) : (cirrus R).map (X.β t a) ≫ A.row h =
    (veil R).map (A.board h t a) :=
  cirrus_ext fun ha e => by
    rw [embed_opn_assoc,d.opn_row,← veil_fog,← Functor.map_comp,A.embed_board,veil_cabin]
    rfl

@[reassoc]
lemma row_proj {q' r'} (k : q' ≤ r') (l : q ≤ q') (u : r' ≤ r) :
    A.row h ≫ (low R).map (A.proj h k l u) = A.row k :=
  opn_ext r fun ha _ => by
    rw [d.opn_row_assoc,d.opn_row,look,look,← Functor.map_comp,A.read_proj]

lemma buoy {m} {ha : (X.X r).High a} {f}
    (w : A.Buoy h ha m f) {Z : Cloud R} {s : Z ⟶ X.skyB} (p : Above m s) :
    s ≫ f ≫ A.look h ha = s ≫ A.row h :=
  post_tail p (opn_ext_tailIncl r m (fun hb l q => (w hb l q).trans (d.opn_row h hb).symm))

end Azure

end Chart

variable {I : Type} {u : I → ℝ} {X : I → Shore R} {p : ∀ i, (X i).QPilot}

lemma ClearDay.azure {X : Shore R} {p : X.QPilot} (d : ClearDay p) : p.chart.Azure := by
  constructor
  intro q r h
  obtain ⟨f,_,w⟩ := d.candidate h
  have z : p.chart.Reads h (X.kill q ≫ f ()) := p.chart.reads h (w ())
  rw [p.chart.row_eq h z]
  exact @z


lemma Clear.row (d : Clear u p) (h : q ≤ r) :
    Flow _ _ u fun i => (p i).chart.row h := by
  obtain ⟨f,mf,w⟩ := d.candidate h
  exact ((d.tame.kill q).flow.comp mf).congr fun i =>
    ((p i).chart.row_eq h ((p i).chart.reads h (w i))).symm

section
variable {X : Shore R}

lemma β_ext_two {Z : Cloud R} {f g : X.skyB ⟶ Z}
    (r : ℝ) {w : Place ℚ} (hw : w ≠ arch)
    (e : ∀ (t a), r ≤ t → Two w a →
       (cirrus R).map (X.β t a) ≫ f = (cirrus R).map (X.β t a) ≫ g) : f = g :=
  opn_ext_two r hw fun ha l s => by
    rw [← X.embed_opn ha (.refl _), Category.assoc, Category.assoc, e _ _ l s]

lemma β_ext {Z : Cloud R} {f g : X.skyB ⟶ Z}
    (r : ℝ)
    (e : ∀ (t a), r ≤ t →
       (cirrus R).map (X.β t a) ≫ f = (cirrus R).map (X.β t a) ≫ g) : f = g :=
  β_ext_two r (other_ne arch) fun t a l _ => e t a l

end

end BSD.P4.Shore


namespace BSD.P4.Calm

open _root_.CategoryTheory CategoryTheory Shore

variable {R : P2.Realization} {X Y : Calm R} {p : X.QPilot} {p' : Y.QPilot} {f : X ⟶ Y}

@[reassoc] lemma Legal.β_row (l : Legal p p' f) (d' : p'.chart.Azure)
    {q r} (h : q ≤ r) (t a) :
    (cirrus R).map (X.β t a) ≫
      (cirrus R).map f.carry.betti ≫ p'.chart.row h =
    (veil R).map (p.chart.board h t a) ≫ (low R).map (l.dmap h) := by
  obtain ⟨b,s⟩ := f.carry.spends a
  have pay : f.carry.Pays t a t b := ⟨f.reaches t,s⟩
  rw [← Category.assoc,← Functor.map_comp,← pay.sectionMap_β,
    Functor.map_comp,Category.assoc,d'.board,← veil_fog,
    ← Functor.map_comp,l.sectionMap_board,Functor.map_comp,veil_cabin]

@[reassoc] lemma Legal.opn_row (l : Legal p p' f) (d' : p'.chart.Azure)
    {q r} (h : q ≤ r) {t a} (ha : (X.X t).High a) :
    X.opn ha ≫ (cirrus R).map f.carry.betti ≫ p'.chart.row h =
    p.chart.look h ha ≫ (low R).map (l.dmap h) := by
  rw [← X.embed_opn ha (.refl _),Category.assoc,l.β_row d',
      ← veil_fog,← Category.assoc,← Functor.map_comp,
      Chart.embed_board]
  rfl

@[reassoc]
lemma Legal.row (l : Legal p p' f) (d : p.chart.Azure) (d' : p'.chart.Azure)
    {q r} (h : q ≤ r) :
    (cirrus R).map f.carry.betti ≫ p'.chart.row h =
      p.chart.row h ≫ (low R).map (l.dmap h) := by
  refine β_ext r fun t a _ => ?_
  rw [d.board_assoc,l.β_row d']

end BSD.P4.Calm

end OAI.NumberTheory.BirchSwinnertonDyer
