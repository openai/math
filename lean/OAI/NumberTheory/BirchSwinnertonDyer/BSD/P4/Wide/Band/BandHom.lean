module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic

/-!
## Maps of bands: intrinsic allowances

A map of bands is specified by a relation of *allowances* (which
output depths are allowed at each input depth), containing those
of some toll. It acts on a band when given allowances at both
endpoints; the actions commute with all transitions.

These data have a canonical maximal extension. We define a morphism
of bands via maximal data. In particular equality of maps is
detected on common allowances.
-/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide.Band

variable {C : Type u} [Category.{v} C] [Preadditive C]

structure Rep (X Y : Band C) where
  Allows : ℝ → ℝ → Prop
  mono {k l k' l'} : Allows k l → k ≤ k' → l' ≤ l → Allows k' l'
  exists_toll : ∃ f : Toll, ∀ k, Allows k (f.edge k)
  app {k k' l l'} (hk : Allows k k') (hl : Allows l l') : X.B k l ⟶ Y.B k' l'
  tr_app {k k' k'' l l' l''} (ak : k' ≤ k) (al : l' ≤ l) (hk : Allows k' k'') (hl : Allows l' l'') :
    X.tr ak al ≫ app hk hl = app (mono hk ak le_rfl) (mono hl al le_rfl)
  app_tr {k k' k'' l l' l''} (hk : Allows k k') (hl : Allows l l') (ak : k'' ≤ k') (al : l'' ≤ l') :
    app hk hl ≫ Y.tr ak al = app (mono hk le_rfl ak) (mono hl le_rfl al)

attribute [reassoc (attr := simp)] Rep.tr_app Rep.app_tr

variable {X Y : Band C}
variable {i j k l i' j' k' l' : ℝ}

namespace Rep
variable (p : Rep X Y)

theorem low (k i : ℝ) : ∃ i' ≤ i, p.Allows k i' :=
  let ⟨_,hf⟩ := p.exists_toll
  ⟨_, inf_le_left, p.mono (hf k) le_rfl inf_le_right⟩

theorem high (j l : ℝ) : ∃ l' ≥ l, p.Allows l' j :=
  let ⟨f,hf⟩ := p.exists_toll
  let ⟨l',h⟩ := f.edge_high j
  ⟨_, le_sup_left, p.mono (hf l') le_sup_right h⟩

/-- Zero leakage: at some allowed endpoints `k,i` and `j,l`, the action from
`[k,j)` to `[i,l)` vanishes. -/
def Valid (k l : ℝ) : Prop :=
  ∃ (i j : ℝ) (hi : p.Allows k i) (hj : p.Allows j l), p.app hi hj = 0

def Maximal : Prop := ∀ ⦃k l⦄, p.Valid k l → p.Allows k l

variable {p}

theorem valid (h : p.Allows k l) : p.Valid k l :=
  ⟨_,_,h,h,(X.empty le_rfl).eq_of_src ..⟩

theorem Valid.mono (h : p.Valid k l) (hk : k ≤ k') (hl : l' ≤ l) : p.Valid k' l' := by
  obtain ⟨_,_,hi,hj,h⟩ := h
  refine ⟨_,_,p.mono hi hk le_rfl,p.mono hj le_rfl hl, ?_⟩
  simpa using congrArg (fun f ↦ X.tr hk le_rfl ≫ f ≫ Y.tr le_rfl hl) h

/-- Comparing maps out of `X[k,l)` by enlarging l. -/
theorem via_long (X : Band C) {k l} {Z} {f g : X.B k l ⟶ Z} {m}
    (h : l ≤ m) (e : X.tr le_rfl h ≫ f = X.tr le_rfl h ≫ g) : f = g :=
  letI := X.epi_tr k h; (cancel_epi _).mp e

theorem via_low (Y : Band C) {k l} {Z} {f g : Z ⟶ Y.B k l} {m}
    (h : m ≤ k) (e : f ≫ Y.tr h le_rfl = g ≫ Y.tr h le_rfl) : f = g :=
  letI := Y.mono_tr h l; (cancel_mono _).mp e

theorem via (X Y : Band C) {k l k' l'} {f g : X.B k l ⟶ Y.B k' l'} {i j}
    (hi : i ≤ k') (hj : l ≤ j)
    (e : X.tr le_rfl hj ≫ f ≫ Y.tr hi le_rfl = X.tr le_rfl hj ≫ g ≫ Y.tr hi le_rfl) : f = g :=
  via_low Y hi (via_long X hj e)

theorem Valid.zero (h : p.Valid k l) (hi : p.Allows k i) (hj : p.Allows j l) : p.app hi hj = 0 := by
  obtain ⟨i',j',_,_,h⟩ := h
  apply via X Y (i := i ⊓ i') (j := j ⊔ j') inf_le_left le_sup_left
  simpa using congrArg (fun f ↦ X.tr le_rfl (le_sup_right (a := j)) ≫ f ≫
    Y.tr (inf_le_right (a := i)) le_rfl) h

variable (p)

/-- Tested action at perhaps not-yet-allowed endpoints. -/
def Realizes (f : X.B k l ⟶ Y.B k' l') : Prop :=
  ∃ (i j : ℝ) (a : i ≤ k') (b : l ≤ j) (hi : p.Allows k i) (hj : p.Allows j l'),
    X.tr le_rfl b ≫ f ≫ Y.tr a le_rfl = p.app hi hj

theorem realizes_app (hi : p.Allows k k') (hj : p.Allows l l') : p.Realizes (p.app hi hj) :=
  ⟨_,_,le_rfl,le_rfl,hi,hj,by simp⟩

variable {p} {f g : X.B k l ⟶ Y.B k' l'}

theorem Realizes.eq (h : p.Realizes f) (a : i ≤ k') (b : l ≤ j)
    (hi : p.Allows k i) (hj : p.Allows j l') :
    X.tr le_rfl b ≫ f ≫ Y.tr a le_rfl = p.app hi hj := by
  obtain ⟨i',j',_,_,_,_,h⟩ := h
  apply via X Y (i := i ⊓ i') (j := j ⊔ j') inf_le_left le_sup_left
  simpa using congrArg (fun f ↦ X.tr le_rfl (le_sup_right (a := j)) ≫ f ≫
    Y.tr (inf_le_right (a := i)) le_rfl) h

theorem Realizes.unique (h : p.Realizes f) (h' : p.Realizes g) : f = g :=
  let ⟨_,_,a,b,hi,hj,e⟩ := h
  via X Y a b (e.trans (h'.eq a b hi hj).symm)

theorem Realizes.pre (h : p.Realizes f) (a : k ≤ i) (b : l ≤ j) :
    p.Realizes (X.tr a b ≫ f) := by
  obtain ⟨_,ha,hi⟩ := p.low k k'
  obtain ⟨_,hb,hj⟩ := p.high l' j
  refine ⟨_,_,ha,hb,p.mono hi a le_rfl,hj,?_⟩
  simpa using X.tr a le_rfl ≫= h.eq ha (b.trans hb) hi hj

theorem Realizes.post (h : p.Realizes f) (a : i ≤ k') (b : j ≤ l') :
    p.Realizes (f ≫ Y.tr a b) := by
  obtain ⟨_,ha,hi⟩ := p.low k i
  obtain ⟨_,hb,hj⟩ := p.high l' l
  refine ⟨_,_,ha,hb,hi,p.mono hj le_rfl b,?_⟩
  simpa using (h.eq (ha.trans a) hb hi hj) =≫ Y.tr le_rfl b

theorem realizes (hk : p.Valid k k') (hl : p.Valid l l') :
    ∃ f : X.B k l ⟶ Y.B k' l', p.Realizes f := by
  obtain ⟨i,a,hi⟩ := p.low k k'
  obtain ⟨j,b,hj⟩ := p.high l' l
  rcases le_total k l with h|h
  swap
  · exact ⟨0,i,j,a,b,hi,hj,by simp [(hl.mono h le_rfl).zero hi hj]⟩
  rcases le_total k' l' with h'|h'
  swap
  · exact ⟨0,i,j,a,b,hi,hj,by simp [(hk.mono le_rfl h').zero hi hj]⟩
  have e : p.app hi hj ≫ Y.tr le_rfl h' = 0 := by rw [p.app_tr]; apply hk.zero
  obtain ⟨f,hf⟩ := (Y.concat a h').kernel _ e
  have e : X.tr h le_rfl ≫ f = 0 := by
    apply via_low Y a
    rw [Category.assoc,hf,p.tr_app,Limits.zero_comp]
    apply hl.zero
  obtain ⟨g,hg⟩ := (X.concat h b).cokernel _ e
  exact ⟨g,i,j,a,b,hi,hj,by rw [← Category.assoc,hg,hf]⟩

variable (p)

def close : Rep X Y where
  Allows := p.Valid
  mono h := h.mono
  exists_toll := let ⟨_,hf⟩ := p.exists_toll; ⟨_,fun k ↦ valid (hf k)⟩
  app hk hl := (realizes hk hl).choose
  tr_app a b hk hl :=
    ((realizes hk hl).choose_spec.pre a b).unique
      (realizes (hk.mono a le_rfl) (hl.mono b le_rfl)).choose_spec
  app_tr hk hl a b :=
    ((realizes hk hl).choose_spec.post a b).unique
      (realizes (hk.mono le_rfl a) (hl.mono le_rfl b)).choose_spec

theorem close_allows (h : p.Allows k k') : p.close.Allows k k' := valid h

theorem close_app (hk : p.Allows k k') (hl : p.Allows l l') :
    p.close.app (p.close_allows hk) (p.close_allows hl) = p.app hk hl :=
  (realizes (valid hk) (valid hl)).choose_spec.unique (p.realizes_app hk hl)

theorem close_maximal : p.close.Maximal := by
  intro k l h
  obtain ⟨_,_,hi⟩ := p.low k l
  obtain ⟨_,_,hj⟩ := p.high l l
  exact ⟨_,_,hi,hj,by rw [← p.close_app]; apply h.zero⟩

variable (q : Rep X Y)

def Match (k l : ℝ) : Prop :=
  ∃ (i j : ℝ) (a : p.Allows k i) (b : p.Allows j l) (c : q.Allows k i) (d : q.Allows j l),
    p.app a b = q.app c d

variable {p q}

theorem Match.symm (h : p.Match q k l) : q.Match p k l :=
  let ⟨_,_,a,b,c,d,e⟩ := h; ⟨_,_,c,d,a,b,e.symm⟩

theorem Match.valid (h : p.Match q k l) (hp : p.Valid k l) : q.Valid k l :=
  let ⟨_,_,a,b,c,d,e⟩ := h; ⟨_,_,c,d,e.symm.trans (hp.zero a b)⟩

theorem Match.eq (h : p.Match q k l)
    (a : p.Allows k i) (b : p.Allows j l) (c : q.Allows k i) (d : q.Allows j l) :
    p.app a b = q.app c d := by
  obtain ⟨i',j',_,_,_,_,h⟩ := h
  apply via X Y (i := i ⊓ i') (j := j ⊔ j') inf_le_left le_sup_left
  simpa using congrArg (fun f ↦ X.tr le_rfl (le_sup_right (a := j)) ≫ f ≫
    Y.tr (inf_le_right (a := i)) le_rfl) h

theorem ext (hp : p.Maximal) (hq : q.Maximal) (h : ∀ k l, p.Match q k l) : p = q := by
  have he : p.Allows = q.Allows := by
    funext k l
    exact propext
      ⟨fun a ↦ hq ((h _ _).valid (valid a)), fun a ↦ hp ((h _ _).symm.valid (valid a))⟩
  rcases p with ⟨A,mp,tp,f,_⟩
  rcases q with ⟨B,mq,tq,g,_⟩
  cases he
  have : @f = @g := by
    funext k i j l a b
    exact (h k l).eq a b a b
  cases this
  rfl

end Rep

structure Hom (X Y : Band C) where
  rep : Rep X Y
  maximal : rep.Maximal

instance : Quiver (Band C) := ⟨Hom⟩

namespace Hom
variable (m n : X ⟶ Y)

def Allows (k l : ℝ) : Prop := m.rep.Allows k l

def app (hk : m.Allows k k') (hl : m.Allows l l') : X.B k l ⟶ Y.B k' l' := m.rep.app hk hl

theorem Allows.mono {m : X ⟶ Y} (h : m.Allows k l) (hk : k ≤ k') (hl : l' ≤ l) :
    m.Allows k' l' := m.rep.mono h hk hl

@[reassoc (attr := simp)]
theorem tr_app (ai : i ≤ k) (aj : j ≤ l) (hi : m.Allows i k') (hj : m.Allows j l') :
    X.tr ai aj ≫ m.app hi hj = m.app (hi.mono ai le_rfl) (hj.mono aj le_rfl) :=
  m.rep.tr_app _ _ _ _

@[reassoc (attr := simp)]
theorem app_tr (hk : m.Allows k k') (hl : m.Allows l l') (ai : i ≤ k') (aj : j ≤ l') :
    m.app hk hl ≫ Y.tr ai aj = m.app (hk.mono le_rfl ai) (hl.mono le_rfl aj) :=
  m.rep.app_tr _ _ _ _

@[simp] theorem app_eq_zero (hi : m.Allows k i) (hj : m.Allows j l) :
    m.app hi hj = 0 ↔ m.Allows k l :=
  ⟨fun h ↦ m.maximal ⟨_,_,hi,hj,h⟩, fun h ↦ (Rep.valid (p:=m.rep) h).zero hi hj⟩

-- Also the direct lemma (good with `reassoc`).
@[reassoc] theorem app_zero_of (hi : m.Allows k i) (hj : m.Allows j l) (h : m.Allows k l) :
    m.app hi hj = 0 := (m.app_eq_zero ..).mpr h

theorem low (k : ℝ) : ∃ i, m.Allows k i := (m.rep.low k k).imp fun _ h ↦ h.2

theorem high (l : ℝ) : ∃ j, m.Allows j l := (m.rep.high l l).imp fun _ h ↦ h.2

def Fits (f : Toll) : Prop := ∀ k, m.Allows k (f.edge k)

theorem fits : ∃ f, m.Fits f := m.rep.exists_toll

theorem Fits.allows {m : X ⟶ Y} {f} (h : m.Fits f) (hl : l ≤ f.edge k) : m.Allows k l :=
  (h k).mono le_rfl hl

theorem Fits.mono {m : X ⟶ Y} {f g} (h : m.Fits f) (hfg : f ≤ g) : m.Fits g :=
  fun _ ↦ h.allows (Toll.edge_le_edge hfg le_rfl)

/-- To test equality one may choose any source upper and target lower
endpoint, for each source lower and target upper endpoint. -/
theorem ext (h : ∀ k l, ∃ (i j : ℝ)
    (a : m.Allows k i) (b : m.Allows j l) (c : n.Allows k i) (d : n.Allows j l),
    m.app a b = n.app c d) : m = n := by
  have hr := Rep.ext m.maximal n.maximal h
  cases m; cases n; cases hr; rfl

theorem both : ∃ f, m.Fits f ∧ n.Fits f :=
  let ⟨_,hf⟩ := m.fits; let ⟨_,hg⟩ := n.fits
  ⟨_,hf.mono le_sup_left,hg.mono le_sup_right⟩

theorem ext_app (h : ∀ ⦃k i j l⦄ (a : m.Allows k i) (b : m.Allows j l)
    (c : n.Allows k i) (d : n.Allows j l), m.app a b = n.app c d) :
    m = n := by
  obtain ⟨f,hm,hn⟩ := m.both n
  refine ext m n fun k l ↦ ?_
  obtain ⟨j,hj⟩ := f.edge_high l
  exact ⟨_,_,hm k,hm.allows hj,hn k,hn.allows hj,h _ _ _ _⟩

end Hom

namespace Rep
variable (p : Rep X Y)

/-- The morphism represented by `p`. -/
def hom : X ⟶ Y := ⟨p.close,p.close_maximal⟩

theorem allows (h : p.Allows k l) : p.hom.Allows k l := p.close_allows h

@[reassoc]
theorem hom_app (hk : p.Allows k k') (hl : p.Allows l l') :
    p.hom.app (p.allows hk) (p.allows hl) = p.app hk hl :=
  p.close_app hk hl

end Rep

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
