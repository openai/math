module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone


/-! ## Impressions of integral operations -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion.Panel

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Filter

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d] {p : Panel C d}
variable {x y z : Wrd d} {ps qs : List (Cut (Local d))} {a b : Local d}

section

variable {I T : Type*} [Finite I] [LinearOrder I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {X Y : Sh I T C} {X' Y' : Sh I T D}
  (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (i : (Sh.push F).obj X = X') (j : (Sh.push F).obj Y = Y')

lemma exists_rel_canon {ps : List (Cut T)} {a}
    (f : Sat (QSlot X ps) (QSlot Y ps) a) :
    ∃ g : Sat (QSlot X' ps) (QSlot Y' ps) a,
      (Txn.canonSlot F i ps).Rel (Txn.canonSlot F j ps) f g := by
  subst X' Y'
  rw [Txn.canonSlot_refl, Txn.canonSlot_refl]
  exact ⟨_, Txn.rel_pushSlot F f⟩

open QSlot

lemma rel_canon_res {ps qs : List (Cut T)}
    (h : Restr X ps qs) (h' : Restr X' ps qs) :
    (Txn.canonSlot F i ps).NatRel (Txn.canonSlot F i qs)
      (res _ _ _ h) (res _ _ _ h') := by
  subst X'
  rw [Txn.canonSlot_refl, Txn.canonSlot_refl]
  apply Txn.natRel_viaPush
  have : Epi ((Sh.push F).map (π X ps)) := by
    rw [← Sh.pushSlot_inv]
    infer_instance
  rw [← cancel_epi ((Sh.push F).map (π X ps)),
    ← (Sh.push F).map_comp_assoc, π_res, Sh.pushSlot_hom,
    ← Category.assoc, Sh.pushSlot_hom, π_res]

end

lemma exists_prints (F : p.ZOp x y ps a) :
    ∃ f : p.QOp x y ps a, p.Prints F f :=
  exists_rel_canon _ _ _ F

abbrev press (F : p.ZOp x y ps a) := (exists_prints F).choose

lemma prints_press (F : p.ZOp x y ps a) :
    p.Prints F (press F) :=
  (exists_prints F).choose_spec

lemma up_res
    (h : QSlot.Restr (p.zX x) ps qs) (h' : QSlot.Restr (p.rX x) ps qs) :
    (p.up x ps).NatRel (p.up x qs) (QSlot.res _ _ _ h) (QSlot.res _ _ _ h') :=
  rel_canon_res _ _ h h'

abbrev Good (p : Panel C d) (x : Wrd d) (ps : List (Cut (Local d))) :=
  IsPMat (localRays d) (p.QL x ps)

lemma Solid.good (h : p.Solid x ps) : p.Good x ps :=
  ((WX.Tray.Solid.blank (x := p.tray x ps) h).push _).pm

lemma up_unique {F : Sat (p.ZL x ps) (p.ZL y qs) a}
    {f g : Sat (p.QL x ps) (p.QL y qs) a}
    (hx : p.Good x ps) (hy : p.Good y qs)
    (hf : (p.up x ps).Rel (p.up y qs) F f)
    (hg : (p.up x ps).Rel (p.up y qs) F g) :
    f = g := by
  apply Sat.ext_Γ_high hx.toIsSheaf hy.toIsSheaf
  refine Eventually.of_forall fun i => (cancel_epi ((p.up x ps).app i).hom).1 ?_
  exact (hf.comm _ _ le_rfl).symm.trans (hg.comm _ _ le_rfl)

variable {F : p.ZOp x y ps a} {G : p.ZOp y z ps b} {f f' : p.QOp x y ps a} {g : p.QOp y z ps b}

lemma Prints.unique (hf : p.Prints F f) (hf' : p.Prints F f')
    (hx : p.Good x ps) (hy : p.Good y ps) :
    f = f' :=
  up_unique hx hy hf hf'

lemma Prints.comp (hf : p.Prints F f) (hg : p.Prints G g) :
    p.Prints (F.comp G) (f.comp g) :=
  Txn.Rel.comp hf hg

lemma Prints.relax (hf : p.Prints F f) (h : a ≤ b) :
    p.Prints (F.relax h) (f.relax h) :=
  Txn.Rel.relax hf h h fun _ _ i => i

/-- Restriction by taking shorter cuts. -/
def Thin {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    (ps qs : List (Cut T)) :=
  ∀ p ∈ ps, ∃ q ∈ qs, q ≤ p

omit [Fintype d] [LinearOrder d] in
lemma Thin.nil : Thin [] ps := by simp [Thin]
omit [Fintype d] [LinearOrder d] in
lemma Thin.refl : Thin ps ps := fun _ h => ⟨_, h, le_rfl⟩

section

open QSlot

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {E : Type*} [Category* E] [Preadditive E] [HasCokernels E]
  {X Y : T ⥤ E} {ps qs : List (Cut T)} {a : T} (h : Thin ps qs)

include h in
lemma Thin.restr (X : T ⥤ E) : Restr X ps qs := by
  intro p hp; obtain ⟨q, hq, e⟩ := h p hp
  exact (killed X hq).mono e

abbrev Thin.res (X : T ⥤ E) := QSlot.res X ps qs (h.restr _)

abbrev Thin.down (f : Sat (QSlot X ps) (QSlot Y ps) a) :=
  f.descend (h.restr _) (h.restr _)

lemma Thin.pre_down (f : Sat (QSlot X ps) (QSlot Y ps) a) :
    (h.down f).prepend (h.res _) = f.append (h.res _) :=
  Sat.ext fun _ _ _ => Sat.res_descend ..

lemma Thin.cancel {f g : Sat (QSlot X qs) (QSlot Y qs) a}
    (e : f.prepend (h.res _) = g.prepend (h.res _)) : f = g := by
  apply Sat.ext
  intro x y hy
  apply (cancel_epi ((h.res X).app x)).mp
  exact congrArg (fun k => k.app x y hy) e

end

lemma Prints.down (hf : p.Prints F f) (h : Thin ps qs)
    (hx : p.Good x ps) (hy : p.Good y qs) :
    p.Prints (h.down F) (h.down f) := by
  obtain ⟨g, hg⟩ := exists_prints (h.down F)
  have e : g = h.down f := by
    apply h.cancel
    refine up_unique hx hy (hg.prepend (up_res (h.restr _) (h.restr _))) ?_
    erw [h.pre_down, h.pre_down]
    exact hf.append (up_res (h.restr _) (h.restr _))
  rwa [← e]

variable {r : Nat.Primes} {k : WKey d} {m : WOp x y} {n : WOp y z}

lemma Horiz.comp (hf : p.Horiz r k F m) (hg : p.Horiz r k G n) :
    p.Horiz r k (F.comp G) (m.comp n) := by
  have cost : (m.comp n).cost ≤ (a + b).eval () := by
    erw [WOp.cost_comp]
    exact add_le_add hf.cost hg.cost
  refine ⟨hf.src, hg.tgt, hf.wf, hf.cuts, hf.single.comp hg.single, cost,
    fun _ => (hf.admits _).comp (hg.admits _), ?_⟩
  intro j
  erw [WOp.eval_comp]
  exact ((hf.rel j).comp (hg.rel j)).relax le_rfl _ ((Active.pin p.W () r j).fee cost)

abbrev Stamp.comp (s : p.Stamp r f) (t : p.Stamp r g) (e : s.key = t.key)
    {h : p.QOp x z ps (a + b)} (eh : f.comp g = h) :
    p.Stamp r h where
  key := s.key
  F := s.F.comp t.F
  m := s.m.comp t.m
  prints := by rw [← eh]; exact s.prints.comp t.prints
  horiz := s.horiz.comp (by rw [e]; exact t.horiz)

section
open Log

lemma mat_mul_I {R : Type*} [Semiring R] {i j k : Shape}
    (e : i = j) {g : Matrix j i R} (hg : HEq g (1 : Matrix i i R))
    (f : Matrix k j R) : HEq (f * g) f := by
  subst j
  rw [eq_of_heq hg, Matrix.mul_one]

lemma mat_I_mul {R : Type*} [Semiring R] {i j k : Shape}
    (e : i = j) {g : Matrix j i R} (hg : HEq g (1 : Matrix i i R))
    (f : Matrix i k R) : HEq (g * f) f := by
  subst j
  rw [eq_of_heq hg, Matrix.one_mul]
end

lemma Q_comp_nsmul (f : p.QOp x y ps a) (g : p.QOp y z ps b) (n : ℕ) :
    f.comp (n • g) = n • f.comp g := by
  exact Sat.ext fun _ _ _ => Preadditive.comp_nsmul ..

lemma Q_nsmul_comp (f : p.QOp x y ps a) (g : p.QOp y z ps b) (n : ℕ) :
    (n • f).comp g = n • f.comp g := by
  exact Sat.ext fun _ _ _ => Preadditive.nsmul_comp ..

lemma Badge.wrap {x' y' z' : Wrd d}
    {f : p.QOp x y [] a} {g : p.QOp x' y' [] b}
    (h : p.Badge f g)
    {u : p.QOp z x [] 0} (hu : p.Gain u)
    {v : p.QOp y' z' [] 0} (hv : p.Gain v) :
    p.Badge (u.comp f) (g.comp v) := by
  obtain ⟨n, hn, r, s, t, _, hm⟩ := h
  refine ⟨n, hn, r, (hu.stamp r).comp s ?_ (Q_comp_nsmul ..),
      t.comp (hv.stamp r) ?_ (Q_nsmul_comp ..), ?_, ?_⟩
  all_goals try rw [Stamp.glob, Stamp.glob]
  all_goals try exact .glob
  intro l
  erw [WOp.mat_comp, WOp.mat_comp]
  exact (mat_mul_I hu.size (hu.one r l) _).trans ((hm l).trans
    (mat_I_mul hv.size (hv.one r l) _).symm)

end BSD.P4.Motion.Panel

end

/-! ## Squeezing through thinner slots

In choosing dense subcuts of the source we also shorten the cut thickness.
Here we prove that a primitive operation with thin source thickness and
another with the ordinary source thickness, certified by the same formula
(badge), are compatible along transition by degree increase and comparison
of cutoffs.

The sensor calculation itself takes place at a **common**, smaller,
thickness. It only uses one prime. -/

@[expose] public noncomputable section

namespace BSD.P4.Motion.Panel

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Filter

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d] {p : Panel C d}
variable {x y z : Wrd d} {ps qs : List (Cut (Local d))} {a b : Local d}

variable {r : Nat.Primes} {k : WKey d}

variable (p)

/-- Matrix scope at a single prime and zone; no motion required. -/
structure Shows (r : Nat.Primes) (k : WKey d) (m : WOp x y)
    (F : p.ZOp x y ps a) : Prop where
  src : p.Solid x ps
  tgt : p.Solid y ps
  atPrime (i : ℕ) : p.W.station.Shows (Active.pin p.W () r i) k.zone.Fits F (m.testMat r i)

variable {p}

namespace Shows

variable {F F' : p.ZOp x y ps a} {m m' : WOp x y}
variable (h : p.Shows r k m F)

lemma hor (hf : p.Horiz r k F m) : p.Shows r k m F where
  src := hf.src
  tgt := hf.tgt
  atPrime i :=
    ⟨hf.src, hf.tgt, _, _, hf.rel i,
      (hf.admits i).shows (hf.single.fits (WZone.fits_zone k))⟩

include h

lemma comp {G : p.ZOp y z ps b} {m₂ : WOp y z}
    (g : p.Shows r k m₂ G) :
    p.Shows r k (m.comp m₂) (F.comp G) where
  src := h.src
  tgt := g.tgt
  atPrime i := by
    erw [show (m.comp m₂).testMat r i = _ from funext (m.testMat_comp m₂ r i)]
    exact (h.atPrime i).comp (g.atPrime i)

lemma relax (hab : a ≤ b) :
    p.Shows r k m (F.relax hab) where
  src := h.src
  tgt := h.tgt
  atPrime i := (h.atPrime i).relax hab

lemma down (w : Thin ps qs) {l : WKey d}
    (e : l.zone ≤ k.zone)
    (hx : p.Solid x qs) (hy : p.Solid y qs) :
    p.Shows r l m (w.down F) where
  src := hx
  tgt := hy
  atPrime i :=
    ((h.atPrime i).descend hx hy (p.W.station.restr_of_le w)).mono
      (fun _ hv => hv.of_le e)

omit h

end Shows

abbrev keys (p : Panel C d) (ps : List (Cut (Local d))) :=
  ps.map (TMap.ofHom (p.W.dial.eval ())).cut

lemma Shows.eq {F F' : p.ZOp x y ps a} {m m' : WOp x y}
    (h : p.Shows r k m F) (h' : p.Shows r k m' F')
    (wf : k.WFAt r)
    (cuts : p.keys ps = k.cuts)
    (hm : ∀ z, HEq (m.mat r z) (m'.mat r z)) :
    F = F' := by
  apply P4.Station.ext_shows_hits h.src h.tgt (P := fun s => ∃ i, Active.pin p.W () r i = s)
  · rintro ⟨⟩; exact ⟨r, fun i => ⟨i, rfl⟩⟩
  rintro _ ⟨i, rfl⟩
  let s := Active.pin p.W () r i
  have e : s.cuts p.W.dial ps = k.scuts r := by
    rw [← k.scuts_zone, WZone.scuts_eq, k.cuts_zone, ← cuts]
    unfold keys; rw [List.map_map]
    rfl
  apply (h.atPrime i).compared (h'.atPrime i) (L := k.Labels)
  · erw [e]
    exact s.sense.accurate_key wf
  · intro z _
    unfold WOp.testMat
    rw [eq_of_heq (hm z)]

def Radio (r : Nat.Primes) (k : WKey d) (m : WOp x y) (f : p.QOp x y ps a) :=
  ∃ F : p.ZOp x y ps a, p.Shows r k m F ∧ p.Prints F f

lemma Stamp.radio {f : p.QOp x y ps a} (s : p.Stamp r f) :
    Radio r s.key s.m f :=
  ⟨_, Shows.hor s.horiz, s.prints⟩

namespace Radio

variable {f f' : p.QOp x y ps a} {m m' : WOp x y}

lemma comp (h : Radio r k m f)
    {g : p.QOp y z ps b} {m₂ : WOp y z}
    (hg : Radio r k m₂ g) :
    Radio r k (m.comp m₂) (f.comp g) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, g₁, g₂⟩ := hg
  ⟨_, h₁.comp g₁, h₂.comp g₂⟩

lemma relax (h : Radio r k m f) (hab : a ≤ b) :
    Radio r k m (f.relax hab) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.relax hab, h₂.relax hab⟩

lemma down (h : Radio r k m f) (w : Thin ps qs) {l : WKey d}
    (e : l.zone ≤ k.zone)
    (hx : p.Solid x qs) (hy : p.Solid y qs) :
    Radio r l m (w.down f) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.down w e hx hy, h₂.down w h₁.src.good hy.good⟩

lemma eq (h : Radio r k m f) (h' : Radio r k m' f')
    (wf : k.WFAt r) (cuts : p.keys ps = k.cuts)
    (hm : ∀ z, HEq (m.mat r z) (m'.mat r z)) :
    f = f' := by
  obtain ⟨F, h₁, h₂⟩ := h
  obtain ⟨_, h₃, h₄⟩ := h'
  obtain rfl := h₁.eq h₃ wf cuts hm
  exact h₂.unique h₄ h₁.src.good h₁.tgt.good

end Radio

lemma Thin.keys (p : Panel C d) (h : Thin ps qs) : Thin (p.keys ps) (p.keys qs) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, e⟩ := h x hx
  exact ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, ((TMap.ofHom (p.W.dial.eval ())).cut).monotone' e⟩

lemma Thin.get {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {a b : Cut T} (h : Thin [b] [a]) : a ≤ b := by
  simpa using h b (by simp)

omit [Fintype d] [LinearOrder d] in
lemma zone_shorter {l : WKey d} (hk : k.Parallel l)
    (wf : k.WFAt r)
    (thin : Thin l.cuts k.cuts) :
    k.zone ≤ l.zone := by
  cases hk with
  | glob => exact le_rfl
  | @pin i v =>
    apply WZone.pin_mono
    simpa using! thin.get.1.1 i
  | @edge i j =>
    apply WZone.edge_mono
    have ne : i ≠ j := wf.1.1
    simpa [ne] using thin.get.1.2 i j

variable {f : p.QOp x y ps a}

lemma Stamp.narrows {x' y' : Wrd d} {g : p.QOp x' y' qs b}
    (s : p.Stamp r f) (t : p.Stamp r g)
    (hk : s.key.Parallel t.key)
    (w : Thin qs ps) :
    s.key.zone ≤ t.key.zone :=
  zone_shorter hk s.horiz.wf (by
    have h := w.keys p
    unfold keys at h
    erw [t.horiz.cuts, s.horiz.cuts] at h
    exact h)

def Rational (p : Panel C d) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ X : Obj p.vp, IsIso (n • 𝟙 X)

variable (hp : p.Rational)
include hp

lemma Rational.cancel_sat (n : ℕ) (hn : 0 < n)
    (f g : p.QOp x y ps a) (h : n • f = n • g) : f = g := by
  apply Sat.ext
  intro i j e
  ext c : 2
  have := hp n hn (((p.QL x ps).obj i).obj c)
  apply (cancel_epi (n • 𝟙 _)).mp
  rw [Preadditive.nsmul_comp, Preadditive.nsmul_comp, Category.id_comp, Category.id_comp]
  exact congrArg (fun k => (k.app i j e).app c) h

lemma Badge.eq {g : p.QOp x y ps b} (h : p.Badge f g) {e}
    (ha : a ≤ e) (hb : b ≤ e) :
    f.relax ha = g.relax hb := by
  obtain ⟨n, hn, r, s, t, hk, hm⟩ := h
  have ta : Radio r s.key t.m (n • g) := by
    have hz := s.narrows t hk Thin.refl
    exact ⟨_, {
      src := t.horiz.src
      tgt := t.horiz.tgt
      atPrime := fun i => ((Shows.hor t.horiz).atPrime i).mono (fun _ hv => hv.of_le hz)
    }, t.prints⟩
  exact hp.cancel_sat n hn _ _ ((s.radio.relax ha).eq (ta.relax hb)
    s.horiz.wf s.horiz.cuts hm)

omit hp in
abbrev card (u : p.QOp x y [] 0) (ps : List (Cut (Local d))) :=
  (Thin.nil (ps := ps)).down u

/-- Compare a thinner-slot operation with another operation at a thicker
cell, after restriction and ascension on both words. -/
lemma Badge.squeeze {x' y' : Wrd d} {g : p.QOp x' y' qs b}
    (h : p.Badge f g)
    {u : p.QOp x x' [] 0} {v : p.QOp y y' [] 0}
    (hu : p.Gain u) (hv : p.Gain v)
    (w : Thin qs ps) (hx : p.Solid x' ps) (hy : p.Solid y' ps)
    {e} (ha : a + 0 ≤ e) (hb : 0 + b ≤ e) :
    (f.comp (card v ps)).relax ha = ((card u ps).comp (w.down g)).relax hb := by
  obtain ⟨n, hn, r, s, t, hk, hm⟩ := h
  apply hp.cancel_sat n hn
  have u' := (hu.stamp r).radio.down Thin.nil
    (show s.key.zone ≤ (hu.stamp r).key.zone from by rw [Stamp.glob]; exact WZone.le_glob)
    s.horiz.src hx
  have v' := (hv.stamp r).radio.down Thin.nil
    (show s.key.zone ≤ (hv.stamp r).key.zone from by rw [Stamp.glob]; exact WZone.le_glob)
    s.horiz.tgt hy
  have e' := ((s.radio.comp v').relax ha).eq
    ((u'.comp (t.radio.down w (s.narrows t hk w) hx hy)).relax hb) s.horiz.wf s.horiz.cuts

  rw [Q_nsmul_comp, show w.down (n • g) = n • w.down g from Sat.descend_nsmul ..,
      Q_comp_nsmul] at e'
  apply e'
  intro z
  rw [WOp.mat_comp, WOp.mat_comp]
  exact (mat_I_mul hv.size (hv.one r z) _).trans ((hm z).trans
    (mat_mul_I hu.size (hu.one r z) _).symm)

omit hp

open QSlot

variable {i i' j j' k' : Local d}

lemma π_card (u : p.QOp x y [] 0) (h : Step (p.rX y) j ps i' qs)
    (le : i + 0 ≤ j) :
    (π _ _).app i ≫ (card u ps).app i j le ≫ h.hom =
      u.app i i' (le.trans h.le) ≫ (π _ _).app i' := by
  have e : (π _ _).app i ≫ (card u ps).app i j le =
      u.app i j le ≫ (π _ _).app j := by
    have hh := Sat.res_descend u
      (Thin.nil (ps := ps) |>.restr _) (Thin.nil (ps := ps) |>.restr _) i j le
    have res_nil (z : Wrd d) : res (p.rX z) [] ps (Thin.nil.restr _) = (π (p.rX z) ps) := by
      erw [← π_res _ [] ps (Thin.nil.restr _), π_nil, Category.id_comp]
    erw [res_nil, res_nil] at hh
    exact hh
  erw [← Category.assoc, e, Category.assoc, h.π_hom, ← NatTrans.naturality,
    Sat.post_assoc]
  rfl

include hp

lemma Badge.twin {x' y' : Wrd d} {g : p.QOp x' y' qs b}
    (h : p.Badge f g)
    {u : p.QOp x x' [] 0} {v : p.QOp y y' [] 0}
    (hu : p.Gain u) (hv : p.Gain v)
    (w : Thin qs ps) (hx : p.Solid x' ps) (hy : p.Solid y' ps)
    (r : Step (p.rX x') i ps i' qs)
    (s : Step (p.rX y') k' ps j' qs)
    (jk : j + 0 ≤ k') (ik : i + b ≤ k')
    (ha : i + a ≤ j) (hb : i' + b ≤ j') :

    f.app i j ha ≫ (card v ps).app j k' jk ≫ s.hom =
      ((card u ps).app i i (add_zero _).le ≫ r.hom) ≫ g.app i' j' hb := by
  have e : r.hom ≫ g.app i' j' hb =
      (w.down g).app i k' ik ≫ s.hom := by
    have hh := r.hom_descend s g (w.restr _) (w.restr _)
      (Thin.refl.restr _) (Thin.refl.restr _) hb ik
    rw [Sat.descend_self] at hh
    exact hh
  have aa : a + 0 ≤ k' - i :=
    le_sub_iff_add_le'.mpr (by rw [add_zero]; exact ha.trans ((add_zero _).symm.le.trans jk))
  have bb : 0 + b ≤ k' - i := by rw [zero_add]; exact le_sub_iff_add_le'.mpr ik
  have hh := congrArg (fun k => k.app i k' (add_sub_cancel ..).le)
    (h.squeeze hp hu hv w hx hy aa bb)
  rw [Sat.relax_app, Sat.relax_app,
    Sat.comp_app _ _ ha jk, Sat.comp_app _ _ (add_zero _).le ik] at hh
  rw [Category.assoc, e, ← Category.assoc, hh, Category.assoc]

omit hp

private lemma onSquare {E D : Type*} [Category* E] [Category* D]
    (F : E ⥤ D) {x y z t : E} {f : x ⟶ y} {g : y ⟶ t}
    {h : x ⟶ z} {k : z ⟶ t} (e : f ≫ g = h ≫ k) :
    F.map f ≫ F.map g = F.map h ≫ F.map k := by
  rw [← F.map_comp, e, F.map_comp]

abbrev song (p : Panel C d) (x : Wrd d) (ps : List (Cut (Local d))) :=
  Γ (p.QL x ps)
abbrev play (p : Panel C d) (x : Wrd d) (ps : List (Cut (Local d))) (i : Local d) :=
  (Γmap (π (p.rX x) ps)).app i

include hp

lemma Badge.square {P Q : Cut (Local d)} (pq : P ≤ Q)
    {f : p.QOp x y [P] a}
    {x' y' : Wrd d} {g : p.QOp x' y' [Q] b}
    (h : p.Badge f g)
    {u : p.QOp x x' [] 0} {v : p.QOp y y' [] 0}
    (hu : p.Gain u) (hv : p.Gain v)
    (hx : p.Solid x' [P]) (hy : p.Solid y' [P])
    (le : i + 0 ≤ i') (le' : j + 0 ≤ j')
    (lo : i - P.val ≤ i' - Q.val)
    (lo' : j - P.val ≤ j' - Q.val)
    (ha : i + a ≤ j) (hb : i' + b ≤ j') :
    ∃ (r : (p.song x [P]).obj i ⟶ (p.song x' [Q]).obj i')
      (s : (p.song y [P]).obj j ⟶ (p.song y' [Q]).obj j'),
      p.play x [P] i ≫ r = u.Γ.app i i' le ≫ p.play x' [Q] i' ∧
      p.play y [P] j ≫ s = v.Γ.app j j' le' ≫ p.play y' [Q] j' ∧
      f.Γ.app i j ha ≫ s = r ≫ g.Γ.app i' j' hb := by

  let δ := Q.val - P.val
  let k := j' - δ
  have hδ : 0 ≤ δ := sub_nonneg.mpr pq
  have ii : i + δ ≤ i' := by
    unfold δ
    rw [add_sub, add_sub_right_comm]; exact add_le_of_le_sub_right lo
  have jj : j + δ ≤ j' := by
    unfold δ
    rw [add_sub, add_sub_right_comm]; exact add_le_of_le_sub_right lo'
  have ik : i + b ≤ k := by
    refine le_sub_iff_add_le.mpr ?_
    rw [add_right_comm]
    exact (add_le_add_left ii b).trans hb
  have jk : j + 0 ≤ k := by rw [add_zero]; exact le_sub_iff_add_le.mpr jj
  have w : Thin [Q] [P] := by simpa [Thin]
  have step (z) : Move (p.rX z) [P] [Q] δ := by
    refine ⟨hδ, ?_⟩
    intro P' hp'
    obtain rfl : P' = P := by simpa using hp'
    have eq : P' + (⟨δ, hδ⟩ : Cut (Local d)) = Q := Subtype.ext (add_sub_cancel ..)
    rw [eq]
    exact killed _ (by simp)
  have r := Step.ofMove (step x') ii
  have s := Step.ofMove (step y') (show k + δ ≤ j' from (sub_add_cancel ..).le)
  let F := sections d (Obj p.vp)
  refine ⟨F.map ((card u [P]).app i i (add_zero _).le ≫ r.hom),
    F.map ((card v [P]).app j k jk ≫ s.hom), ?_, ?_, ?_⟩
  · exact onSquare F (π_card u r (add_zero _).le)
  · exact onSquare F (π_card v s jk)
  · exact onSquare F (h.twin hp hu hv w hx hy r s jk ik ha hb)

end BSD.P4.Motion.Panel

end
end OAI.NumberTheory.BirchSwinnertonDyer
