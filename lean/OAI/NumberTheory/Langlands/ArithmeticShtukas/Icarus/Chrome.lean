module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Label
public import OAI.NumberTheory.Langlands.LatticeModifications.CrateJacket

/-!
# Static chrome: carriage imprints

When the ambient representative of a carriage is the K-oriented lift of a
static carriage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}
variable {X Y Z : K} {g h k : Grade}

/-- Ambient book. -/
abbrev sky (E : Costumer K) (T : Tray) := E.ambient T

/-- Grade tab. -/
abbrev leaf (x : Costume E S) (T : Tray) (g) := Tab.pure x ((sky E T).v g)

namespace Tab
variable (a : Tab x X) (b : Tab x Y) (c : Tab x Z)

abbrev bed (T : Tray) (g) := a.pair (leaf x T g)

abbrev trace (f : Mor X Y) := a.iso.hom ≫ₐ x.wire.map f ≫ₐ b.iso.inv

lemma traced (f : Mor X Y) : a.Pull b f (a.trace b f) := a.frame.lifts_image _ _

abbrev metal (f : Mor X Y) : a.Arr b := x.B.F.map (a.trace b f)

end Tab

abbrev Tile (E : Costumer K) (T : Tray) := Car (sky E T) (Active.id K)

namespace Tab
variable (a : Tab x X) (b : Tab x Y)

abbrev Cart (T : Tray) (g) := Car (x.backdrop T) x.B.A g a.aux b.aux

abbrev Gear (r : S.Record) (g) := Car (x.gear r) x.B.A g a.aux b.aux

abbrev stamp (f : Tile E T g X Y) : a.Cart b T g :=
  .mk (a.metal (b.bed T g) f.arr)

end Tab

def Chrome (j : x.Jacket r T) (a : Tab x X) (b : Tab x Y)
    (f : Tile E T g X Y) (m : a.Gear b r g) : Prop :=
  j.coat.Rep m (a.stamp b f)

namespace Tab
variable (a : Tab x X) (b : Tab x Y) (c : Tab x Z)

lemma gradeMul (x : Costume E S) (T : Tray) (e : g + h = k) :
    ((leaf x T g).pair (leaf x T h)).Pull (leaf x T k)
      ((sky E T).mul e) ((x.backdrop T).mul e) := by
  have t := (join x ..).seq (wired x ((sky E T).mul e))
  rw [Mor.aid_seq] at t
  exact t

lemma gradeUnit (x : Costume E S) (T : Tray) :
    (one x).Pull (leaf x T 0) (sky E T).unit.hom (x.backdrop T).unit.hom := by
  have t := (unit x).seq (wired x (sky E T).unit.hom)
  rw [Mor.aid_seq] at t
  exact t

lemma gradeJoin (T : Tray) (e : g + h = k) :
    ((a.bed T h).pair (leaf x T g)).Pull (a.bed T k)
      ((sky E T).join X e) ((x.backdrop T).join a.aux e) :=
  (a.assoc ..).seq ((gradeMul x T _).wl a)

lemma eta (T : Tray) :
    a.Pull (a.bed T 0) ((sky E T).eta X).hom ((x.backdrop T).eta a.aux).hom :=
  a.runit.inv.seq ((gradeUnit x T).wl a)

lemma Pull.metal_eq {a : Tab x X} {b : Tab x Y} {f p}
    (h : a.Pull b f p) : a.metal b f = x.B.F.map p :=
  congrArg _ ((a.traced b f).unique h)

lemma mzero : a.metal b 0 = 0 := by simp [metal, trace]

lemma madd (f f' : Mor X Y) :
    a.metal b (f+f') = a.metal b f + a.metal b f' := by simp [metal, trace, Mor.add_seq, Mor.seq_add]

lemma mid : a.metal a (aid X) = aid _ := by simp [metal, trace]

lemma mseq (f : Mor X Y) (g' : Mor Y Z) :
    a.metal c (f ≫ₐ g') = a.metal b f ≫ₐ b.metal c g' :=
  ((a.traced b f).seq (b.traced c g')).metal_eq.trans (x.B.F.map_seq ..)

lemma mwr (f : Mor X Y) :
    (a.pair c).metal (b.pair c) ((Active.id K).wr f Z) = x.B.A.wr (a.metal b f) c.aux :=
  ((a.traced b f).wr c).metal_eq.trans (x.B.A.wr_passive ..).symm

lemma mwl (f : Mor X Y) :
    (c.pair a).metal (c.pair b) ((Active.id K).wl Z f) = x.B.A.wl c.aux (a.metal b f) := by
  have e : (Active.id K).wl Z f = Z ◁ₐ f := (Active.id K).wl_passive Z f
  rw [e]
  exact ((a.traced b f).wl c).metal_eq.trans (x.B.A.wl_passive ..).symm

lemma act (f : Tile E T h X Y) (e : g+h=k) :
    (a.stamp b f).act e = (a.bed T g).metal (b.bed T k) (f.act e) := by
  change _ = (a.bed T g).metal (b.bed T k) ((Active.id K).wr f.arr ((sky E T).v g) ≫ₐ (sky E T).join Y e)
  rw [mseq _ ((b.bed T h).pair (leaf x T g)), (b.gradeJoin T e).metal_eq]
  erw [a.mwr (b.bed T h) (leaf x T g) f.arr]
  rfl

lemma wsL (f : Tile E T h X Y) :
    (c.pair a).stamp (c.pair b) (f.whiskL Z) = (a.stamp b f).whiskL c.aux := by
  change (c.pair a).metal ((c.pair b).bed T h) (_ ≫ₐ (tAssoc ..).inv) = _
  rw [mseq _ (c.pair (b.bed T h)), (c.assoc b (leaf x T h)).inv.metal_eq]
  erw [a.mwl (b.bed T h) c f.arr]
  rfl

lemma wsR (f : Tile E T h X Y) :
    (a.pair c).stamp (b.pair c) (f.whiskR Z) = (a.stamp b f).whiskR c.aux := by
  change (a.pair c).metal ((b.pair c).bed T h)
    ((tBraid ..).hom ≫ₐ _ ≫ₐ ((tBraid ..).inv ▷ₐ _)) = _
  rw [mseq _ (c.pair a), mseq _ ((c.pair b).bed T h), (a.braid c).metal_eq,
    ((b.braid c).inv.wr (leaf x T h)).metal_eq]
  change _ ≫ₐ ((c.pair a).stamp (c.pair b) (f.whiskL Z)).arr ≫ₐ _ = _
  rw [wsL]
  rfl

lemma thenStamp (f : Tile E T g X Y) (q : Tile E T h Y Z) (e : g+h=k) :
    a.stamp c (f.thenTo q e) = (a.stamp b f).thenTo (b.stamp c q) e := by
  change a.metal _ (f.arr ≫ₐ q.act e) = _
  rw [mseq _ (b.bed T g), ← act]
  rfl

end Tab

namespace Chrome

variable (j : x.Jacket r T) (a : Tab x X) (b : Tab x Y)

lemma zero : Chrome j a b (0 : Tile E T g X Y) 0 := by
  have e : a.stamp b (0 : Tile E T g X Y) = 0 := Tab.mzero _ _
  rw [Chrome, e]
  exact j.coat.zero

lemma idle (f : Mor X Y) : Chrome j a b (.pure _ _ f) (.pure _ _ (a.metal b f)) := by
  have e : a.stamp b (.pure (sky E T) _ f) = .pure _ _ (a.metal b f) := by
    change a.metal (b.bed T _) (f ≫ₐ ((sky E T).eta Y).hom) = _
    rw [Tab.mseq _ b, (b.eta T).metal_eq]
    rfl
  rw [Chrome, e]
  exact j.coat.pure ..

variable {j a b} {f : Tile E T g X Y} {m : a.Gear b r g}

lemma add (p : Chrome j a b f m) {f' m'} (q : Chrome j a b f' m') :
    Chrome j a b (f+f') (m+m') := by
  have e : a.stamp b (f+f') = a.stamp b f + a.stamp b f' := Tab.madd _ _ f.arr f'.arr
  rw [Chrome, e]
  exact Coat.Rep.add p q

lemma whiskL (c : Tab x Z) (p : Chrome j a b f m) :
    Chrome j (c.pair a) (c.pair b) (f.whiskL Z) (m.whiskL c.aux) := by
  rw [Chrome, Tab.wsL]; exact Coat.Rep.whiskL p _

lemma whiskR (c : Tab x Z) (p : Chrome j a b f m) :
    Chrome j (a.pair c) (b.pair c) (f.whiskR Z) (m.whiskR c.aux) := by
  rw [Chrome, Tab.wsR]; exact Coat.Rep.whiskR p _

lemma thenTo {c : Tab x Z} (p : Chrome j a b f m)
    {f' : Tile E T h Y Z} {m'} (q : Chrome j b c f' m') (e : g+h=k) :
    Chrome j a c (f.thenTo f' e) (m.thenTo m' e) := by
  rw [Chrome, Tab.thenStamp _ b]
  exact Coat.Rep.thenTo p q e

lemma regrade (p : Chrome j a b f m) (e : g=h) :
    Chrome j a b (f.regrade e) (m.regrade e) := by subst h; exact p

end Chrome

lemma Chrome.legal (j : x.Jacket r T) (d : j.coat.Ink x.B.A) (s : Still x d.toMedium)
    {a : Tab x X} {b : Tab x Y} {f : Tile E T g X Y} {m} (p : Chrome j a b f m) :
    d.Legal m :=
  ⟨_,p,(a.traced (b.bed T g) f.arr).admits s⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
