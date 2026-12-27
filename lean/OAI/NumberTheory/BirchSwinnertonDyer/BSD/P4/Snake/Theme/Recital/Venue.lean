module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Tempo.Composition.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Print
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parse

/-!
# Arithmetic venue for the P4 factorization

Take exactly the given profile, interpolated to a coefficient instrument.
Orchestra uses the zone windows directly, evaluated at the only row,
in each case over that zone's own support. Phase is trivial.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 BSD.Bound P6 P6.Motion
open Log

namespace Theme.Recital

set_option maxHeartbeats 30000

variable {T : Theme} {C : Context} {coeff : ℝ → Wrd Unit}
  {cap : ℝ → Wide.Pole (BSD.Place ℚ)}
  (h : T.Recital C coeff cap)
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

section

lemma interpolate_aux (s : Finset ℝ) (c : ℝ → Wrd Unit) (w : WW Unit)
    (hc : ∀ x ∈ s, (c x).bare = w) :
    ∃ d : Instruments, ∀ x ∈ s, d.tune x = c x := by
  induction w generalizing c with
  | base n =>
    exact ⟨.base n, fun _ hx => (WW.eq_base_of_bare_eq (hc _ hx)).symm⟩
  | atom a u =>
    choose! p hp using fun x hx => WW.atom_of_bare_eq (hc x hx)
    exact ⟨.atom a (fun x => (p x).2), fun x hx => (hp x hx).symm⟩
  | mul y z ihy ihz =>
    choose! a b eq ha hb using fun x hx => WW.prod_of_bare_eq (hc x hx)
    obtain ⟨d,hd⟩ := ihy a ha
    obtain ⟨k,hk⟩ := ihz b hb
    refine ⟨d * k, fun x hx => ?_⟩
    change d.tune x * k.tune x = _
    rw [hd x hx,hk x hx,eq x hx]

include h in
lemma interpolate : ∃ d : Instruments, ∀ x ∈ T.all, d.tune x = coeff x := by
  rcases T.all.eq_empty_or_nonempty with eq|⟨x,hx⟩
  · exact ⟨1, by simp [eq]⟩
  apply interpolate_aux _ _ (coeff x).bare
  intro y hy
  rcases lt_trichotomy y x with lt|rfl|gt
  · exact (h.spacing.switch hy hx lt).bare_eq
  · rfl
  · exact (h.spacing.switch hx hy gt).bare_eq.symm

end

/-- One row. -/
abbrev row := (0 : Unit → ℝ)

/-- The performed profile. -/
def X : Perf C T row row where
  song := {
    zone := h.zone
    b := h.b
    coeff := h.interpolate.choose
    cap x := .const _ (cap x)
    fee _ := 0
    fee_nonneg _ := le_rfl
    bonus _ := 0
    bonus_nonneg _ := le_rfl
    switch l := by
      rw [h.interpolate.choose_spec _ l.tail,h.interpolate.choose_spec _ l.head]
      exact h.spacing.switch l.tail l.head l.lt
    pay := by
      intro e l _ i
      have bill : (T.clock e).switchFee h.interpolate.choose =
          (T.clock e).switchFee (coeff e.1) := by
        rw [← h.interpolate.choose_spec _ l.tail]
        exact (Spoke.switchFee_stage ..).symm
      rw [bill]
      change _ + Finsupp.single _ (0 + 0) ≤ _
      rw [add_zero,Finsupp.single_zero,add_zero]
      exact h.spacing.pay l.tail l.head l.lt
  }
  S := {
    idx := id
    lin := Budget.basic_lin_inv row
    place _ := .full
    cost := Lin.const _ _
  }

lemma tune_X (hx : x ∈ T.all) : h.X.song.tune x = coeff x :=
  h.interpolate.choose_spec x hx

lemma place_X (i) : h.X.place i = .full := rfl

abbrev W (o) := h.X.W o

lemma tone_X (hx : x ∈ T.all) (i) : h.X.tone x i = coeff x := by
  rw [Perf.tone,place_X,Place.full_logLen,WW.shift_zero,h.tune_X hx]

lemma spoke_X (e) (i) : h.X.spoke e i = T.clock e := by
  ext g t
  rw [(h.X.zoom e i).apply,place_X,Place.full_len,one_mul]

lemma cap_X (x) (i) : h.X.cap x i = cap x := by
  rw [Perf.cap_apply,place_X,Place.full_len,one_smul]; rfl

lemma cap_const (x) : h.X.cap x = .const _ (cap x) :=
  Ctrl.ext (funext (h.cap_X x))

lemma base_X (o) : h.X.base (o.axes T) = LegTwist.base (h.W o).ref := by
  have e : h.X.S.dock = fun _ _ => Dock.full :=
    funext fun _ => Place.full_dock
  rw [Perf.base,e,baseline_full]
  rfl

section
variable (C T)

abbrev ring (o : Voice) := C.inBlock ↑(o.axes T)

abbrev room (o) := RawOver (ring T C o)

abbrev unit (o) : room T C o := Proj.one _

end

/-- Evaluate at the unique row. -/
abbrev eval (o) : (h.W o).vp ⥤ room T C o := VP.evalOver ()

include h in
lemma cross (d : Duet) : Cross (ring T C d.left) (ring T C d.right) (ring T C d.out) :=
  (h.X.apart d).cross (.clear _) ()

abbrev kron (d) := (h.cross d).kron

abbrev K (d : Duet) : BiAdd (room T C d.left) (room T C d.right) (room T C d.out) :=
  (h.kron d).biAdd

abbrev σ : (h.K .ba).Assoc (h.K .al) (h.K .bal) (h.K .bal') where
  app i a x := ((h.kron .ba).assoc (h.kron .bal) (h.kron .al) (h.kron .bal') i a x).iso
  naturality f g k := (h.kron .ba).assoc_natural (h.kron .bal) (h.kron .al) (h.kron .bal') f g k

lemma eval_add (o) : (h.eval o).Additive := by
  change (VP.evalOver _).Additive
  infer_instance

attribute [local instance] eval_add

abbrev paint (o) : (h.W o).Paint (room T C o) := ⟨h.eval o⟩

abbrev pair (d) : WX.Paint.Pair (h.X.L d) (h.X.R d)
    (h.paint d.left) (h.paint d.right) (h.paint d.out) (h.K d) where
  apart := h.X.apart d
  cmp := {
    app := fun _ _ => Iso.refl _
    naturality := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
  }

/-- Raw orchestra. -/
@[instance_reducible]
def M : h.X.Orchestra where
  player o := .silent _ _ (h.paint o)
  K := h.K
  pair := h.pair
  σ := h.σ
  exterior _ := Perf.Glow.dim_exterior _
  coherent := by
    intro i a x
    let iso := h.σ.app ((h.eval _).obj i) ((h.eval _).obj a) ((h.eval _).obj x)
    change iso.hom ≫ (h.K _).map (𝟙 _) (𝟙 _) ≫ 𝟙 _ =
      (h.K _).map (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫ iso.hom
    simp only [BiAdd.map_id,Category.id_comp,Category.comp_id]

abbrev player := h.M.player

/-! ## Lyrics on the actual complexes -/

open Dawn

/-- Frame is unchanged by offset zero. -/
abbrev again {I : Type*} [Preorder I] [Finite I]
    {D : Type*} [Category* D] [Preadditive D]
    {c : Cell I} {Y : I ⥤ D} {K : CochainComplex D ℤ} (f : c.Frame Y K) :
    (c.offset 0).Frame Y K where
  π := f.π
  ι := f.ι
  π_zero hc := f.π_zero (by simpa using hc)
  ι_zero hc := f.ι_zero (by simpa using hc)
  ι_π hc := f.ι_π (by simpa using hc)
  ι_π_ne := f.ι_π_ne
  total := f.total
  matrix _ _ _ hc := f.matrix _ _ _ (by simpa using hc)

abbrev U (T C) := unit T C .ba
abbrev V (T C) := unit T C .al

abbrev lunit :
    (h.K .bal).left (U T C) ≅ RawOver.enlarge (h.cross .bal).right :=
  NatIso.ofComponents (fun _ => ((h.kron .bal).lunit (RawOver.enlargeReindex (h.cross _).right) _).iso)
    ((h.kron .bal).lunit_natural (RawOver.enlargeReindex (h.cross _).right))

abbrev runit :
    (h.K .bal').right (V T C) ≅ RawOver.enlarge (h.cross .bal').left :=
  NatIso.ofComponents (fun _ => ((h.kron .bal').runit
      (RawOver.enlargeReindex (h.cross _).left) _).iso)
    ((h.kron .bal').runit_natural (RawOver.enlargeReindex (h.cross _).left))

section

variable (back : ↥T.A → room T C .a)

/-- Distribute negative coefficients according to degree. -/
def pool (n : ℤ) : room T C .a := by
  classical
  exact if p : ∃ a : ↥T.A, note T 0 a = n then back p.choose else 0

lemma pool_note (a : ↥T.A) : pool back (note T 0 a) = back a := by
  unfold pool
  split
  · next e =>
      apply congrArg back
      refine Subtype.ext ((idx_eq_iff e.choose.prop a.prop).mp ?_)
      exact_mod_cast add_left_cancel e.choose_spec
  · next e => exact (e ⟨a,rfl⟩).elim

lemma pool_zero (n) (hn : ∀ a ∈ T.A, note T 0 a ≠ n) : IsZero (pool back n) := by
  unfold pool
  split
  · next e => obtain ⟨a,ha⟩ := e; exact (hn _ a.prop ha).elim
  · exact isZero_zero _

end

/-- Raw endpoint diagram with support. -/
structure Folder (T : Theme) (C : Context) where
  val : Faces T.posLists ⥤ Raw C.R.A
  over {i j} (f : i ⟶ j) : (val.map f).over (C.inBlock ↑j.val)

abbrev folder : Folder T C := ⟨h.positive.score, h.positive.score_map_over⟩

namespace Folder

variable (D : Folder T C)

/-- The ribbon diagram on a positive list in a voice. -/
abbrev notes (o : Voice) {J} (q : J ⊆ T.posLists) (sub : J ⊆ o.axes T) :
    Faces J ⥤ room T C o :=
  RawOver.liftFunctor ((subfan q).functor ⋙ D.val) (fun {_ j} f i k =>
    C.inBlock_mono (Finset.coe_subset.mpr (j.property.1.trans sub))
      (D.over ((subfan q).functor.map f) i k))

/-- The actual simplex arc. -/
abbrev arc (o : Voice) {J} (q : J ⊆ T.posLists) (sub : J ⊆ o.axes T) :
    Arc (room T C o) 0 J where
  curve := (fan J).cochain (D.notes o q sub)
  faces := D.notes o q sub
  frame := again (.canonical (fan J) _)

abbrev L := D.arc .l T.L_pos le_rfl
abbrev B := D.arc .b T.B_pos le_rfl
abbrev Y := D.arc .joint (subset_refl _) T.pos_all

section

variable {J : Finset ℝ} (q : J ⊆ T.posLists) (sub : J ⊆ o.axes T)
abbrev enlarge (T C) (o) : room T C o ⥤ room T C .joint :=
  RawOver.enlarge (C.inBlock_mono (o.sub T))

lemma enlarge_obj (i) : (enlarge T C o).obj ((D.notes o q sub).obj i) =
    D.Y.faces.obj (subfan q i) := rfl

lemma raw_map {i j} (f : i ⟶ j) :
    ((D.notes o q sub).map f).raw = D.val.map ((subfan q).functor.map f) := rfl

lemma enlarge_map {i j} (f : i ⟶ j) :
    (enlarge T C o).map ((D.notes o q sub).map f) =
      D.Y.faces.map ((subfan q).functor.map f) := by
  refine Proj.Hom.raw_ext ((RawOver.raw_enlarge_map _ _).trans ?_)
  exact (D.raw_map q sub f).trans
    (D.raw_map (o := .joint) (subset_refl _) T.pos_all ((subfan q).functor.map f)).symm
end

abbrev chime {Q : Type*} [Category* Q] [Preadditive Q]
    {J} (q : J ⊆ T.posLists) (sub : J ⊆ o.axes T)
    (F : BiAdd (room T C o) Q (room T C .joint)) (u : Q)
    (e : F.right u ≅ RawOver.enlarge (C.inBlock_mono (o.sub T))) :
    (D.arc o q sub).faces ⋙ F.right u ≅ (subfan q).functor ⋙ D.Y.faces :=
  NatIso.ofComponents (fun i => e.app ((D.notes o q sub).obj i))
    (fun f => (e.hom.naturality ((D.notes o q sub).map f)).trans
      (congrArg (_ ≫ ·) (D.enlarge_map q sub f)))

abbrev hook {Q : Type*} [Category* Q] [Preadditive Q]
    {J} (q : J ⊆ T.posLists) (sub : J ⊆ o.axes T)
    (F : BiAdd (room T C o) Q (room T C .joint)) (u : Q)
    (e : F.right u ≅ enlarge T C o) :
    Hook q F (D.arc o q sub) u D.Y :=
  .ofNat _ _ _ _ _ (D.chime q sub F u e)

abbrev hookL : Hook T.L_pos (h.K .bal).flip D.L (U T C) D.Y :=
  D.hook (o := .l) _ le_rfl (h.K .bal).flip (U T C) h.lunit

abbrev hookR : Hook T.B_pos (h.K .bal') D.B (V T C) D.Y :=
  D.hook (o := .b) _ le_rfl (h.K .bal') (V T C) h.runit

/-- Lyrics on actual endpoint complexes. -/
abbrev lyrics (back : ↥T.A → room T C .a) : Lyrics T h.M.key 0 where
  left := D.L
  back := pool back
  silence := pool_zero back
  right := D.B
  joint := D.Y
  u := U T C
  w := V T C
  r := D.hookL h
  s := D.hookR h

lemma forget_Y : D.Y.faces ⋙ RawOver.forget _ = D.val := rfl

end Folder
end Theme.Recital
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
