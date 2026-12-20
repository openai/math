module

public import OAI.NumberTheory.BSD.C06.Frame.Ledger
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Mat.Link
public import OAI.NumberTheory.BSD.Cat.ScaleDefs
public import OAI.NumberTheory.BSD.C06.Split.Defs
public import OAI.NumberTheory.BSD.C06.Lex.WidthPush
public import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.C06.Split.Action
import OAI.NumberTheory.BSD.Prob.Label.Map
import OAI.NumberTheory.BSD.C06.Poly.EulerMore

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C06.Frame

variable {ι κ γ : Type} [Finite ι] [Finite κ] [Finite γ]

section

variable {C D : Stage} {F : AddFun C D}
variable {X Y : C.Obj} {x y : D.Obj}
variable {l : F.Link X x} {m : F.Link Y y} {f : X ⟶ₒ Y} {g : x ⟶ₒ y}

namespace Copy

lemma arrow_rel (ι : Type) [Finite ι] (h : l.relHom m f g) :
    (l.copies ι).relHom (m.copies ι) (arrow ι f) (arrow ι g) :=
  AddFun.Link.rel_piMap fun _ => h

lemma dup_rel (ι : Type) [Finite ι] {U u} (h : l.relCut U u) :
    (l.copies ι).relCut (dup ι U) (dup ι u) :=
  AddFun.Link.rel_pi_cut fun _ => h

lemma group_rel (l : F.Link X x) (e : γ × ι ≃ κ) :
    (l.copies κ).relHom ((l.copies ι).copies γ)
      (groupIso e X).hom (groupIso e x).hom := by
  apply AddFun.Link.rel_into_pi
  intro j
  apply AddFun.Link.rel_into_pi
  intro i
  exact AddFun.Link.rel_eval (fun _ => l) (e (j,i))

variable [F.Exact]

lemma amp_rel {U u} (e : γ × ι ≃ κ) (h : (l.copies ι).relCut U u) :
    (l.copies κ).relCut (amp e U) (amp e u) :=
  (group_rel l e).comap (dup_rel _ h)

lemma push_meet (l : F.Link X x) (S : Cuts ι X) (T : Cuts κ X) :
    (l.copies (ι × κ)).cut (meet S T) =
      meet ((l.copies ι).cut S) ((l.copies κ).cut T) :=
  (amp_rel _ ((l.copies ι).rel_cut S)).inf (amp_rel _ ((l.copies κ).rel_cut T))

lemma push_join (l : F.Link X x) (S : Cuts ι X) (T : Cuts κ X) :
    (l.copies (ι × κ)).cut (join S T) =
      join ((l.copies ι).cut S) ((l.copies κ).cut T) :=
  (amp_rel _ ((l.copies ι).rel_cut S)).sup (amp_rel _ ((l.copies κ).rel_cut T))

lemma push_dist [C.Full] [D.Full] (l : F.Link X x) {c} (h : F.Scales c) (U V) :
    dist (l.cut U) (l.cut V) = c * dist U V := by
  simp only [dist_eq_d1, d1_eq, gap_eq, ← l.cut_inf, l.len_cut_of_scales h, mul_add, mul_sub]

lemma push_err [C.Full] [D.Full] (l : F.Link X x) {c} (h : F.Scales c)
    (S : Cuts ι X) (U) :
    err ((l.copies ι).cut S) (l.cut U) = c * err S U := by
  rw [err, err, ← (dup_rel ι (l.rel_cut U)).eq, push_dist _ h, mul_div_assoc]

end Copy

namespace Profile

def push (p : Profile X) (l : F.Link X x) : Profile x where
  cut e r := (l.copies _).cut (p.cut e r)

lemma push_rel (p : Profile X) (l : F.Link X x) (e) (r : Row ι) :
    (l.copies ι).relCut (p.cut e r) ((p.push l).cut e r) :=
  (l.copies ι).rel_cut _

variable {p : Profile X} {q : Profile Y}

lemma Maps.push (h : p.Maps f q) (k : l.relHom m f g) :
    (p.push l).Maps g (q.push m) :=
  fun e r => Hom.map_le.mp ((Copy.arrow_rel _ k).map_le
    (p.push_rel l e r) (q.push_rel m e r) (Hom.map_le.mpr (h e r)))

lemma reflects_maps [F.Faithful] (k : l.relHom m f g)
    (h : (p.push l).Maps g (q.push m)) :
    p.Maps f q :=
  fun e r => Hom.map_le.mp (((Copy.arrow_rel _ k).map_le_iff
    (p.push_rel l e r) (q.push_rel m e r)).mp (Hom.map_le.mpr (h e r)))

lemma Matches.push [F.LExact] (h : p.Matches f q) (k : l.relHom m f g) :
    (p.push l).Matches g (q.push m) := by
  apply matches_of_cut
  intro I _ e r
  refine (p.push_rel l e r).unique ?_
  rw [h.cut e r]
  exact (Copy.arrow_rel _ k).comap (q.push_rel m e r)

end Profile

end

open Copy

variable {R S : RankStage} {F : AddFun R.C S.C}
variable {A B : R.C.Obj} {X Y : S.C.Obj}
variable {E : Geo} {σ τ : Type} {s t : Scope}
variable {l : F.Link A X}

namespace Model

/-- Row-kernel naturality through a link (also useful for products). -/
lemma kernel_rel [F.LExact] {m : Model E R s A} {n : Model E S t X}
    (r : Row ι)
    {u : F.Link (m.lex.eval (dflt s)) (n.lex.eval (dflt t))}
    {v : F.Link (m.lex.eval (dflt s + r.D)) (n.lex.eval (dflt t + r.D))}
    (point : l.relHom u m.point.hom n.point.hom)
    (act : ∀ i, u.relHom v (m.lex.act _ _ (r.a i)) (n.lex.act _ _ (r.a i))) :
    (l.copies ι).relCut (m.kernel r) (n.kernel r) :=
  (arrow_rel _ point).comap (AddFun.Link.rel_descPi act).ker

lemma profile_rel [MarkAPI] (m : Model E R s A) (n : Model E S t X) (b : Edge)
    (h : ∀ {ι} [Finite ι] (r : Row ι), r.Ok E b.scope →
      (l.copies ι).relCut (m.kernel r) (n.kernel r)) :
    n.profile b = (m.profile b).push l := by
  apply Profile.ext
  intro I _ e r
  symm
  change (l.copies I).cut ((m.profile b).cut e r) = _
  by_cases k : e.a.color = b.a.color ∧ r.Ok E e.scope
  · rw [profile_cut _ k.1 k.2, profile_cut _ k.1 k.2]
    exact h _ (k.2.relocate k.1)
  · rw [profile_cut_bad _ k, profile_cut_bad _ k, AddFun.Link.cut_top]

variable [F.Exact] (m : Model E R s A) (l : F.Link A X)
variable (hF : F.Linear R.k.toScalars S.k.toScalars)

@[implicit_reducible] def push : Model E S s X where
  lex := m.lex.push F
  ad := m.ad
  pd := m.pd.push F
  lin := m.lin.push hF
  point := l.mapIso (F.root _) m.point

lemma push_kernel (r : Row ι) :
    (l.copies ι).relCut (m.kernel r) ((m.push l hF).kernel r) :=
  kernel_rel (m := m) (n := m.push l hF) (v := F.root _) r (l.rel_mapIso (F.root _) m.point).hom (fun _ => F.root_rel_map _)

lemma push_profile [MarkAPI] (b : Edge) :
    (m.push l hF).profile b = (m.profile b).push l :=
  profile_rel _ _ _ (fun r _ => m.push_kernel l hF r)

lemma push_euler [EP.EulerAPI] {c : ℝ} (hc : F.Scales c) :
    (m.push l hF).euler = c • m.euler :=
  (m.lex.rootLink F).volEuler_push_eq_smul (m.good (dflt_valid m.ad)).hasGood hc.vol_obj

end Model

namespace Tape

def push (T : Tape E R σ A) (l : F.Link A X) : Tape E S σ X where
  profile i e := (T.profile i e).push l

variable {T : Tape E R σ A}

lemma Maps.push {U : Tape E R σ B} {f g} {m : F.Link B Y}
    (h : T.Maps f U) (k : l.relHom m f g) :
    (T.push l).Maps g (U.push m) :=
  fun i e => Profile.Maps.push (h i e) k

lemma reflects_maps [F.Faithful] {U : Tape E R σ B} {f g} {m : F.Link B Y}
    (k : l.relHom m f g) (h : (T.push l).Maps g (U.push m)) :
    T.Maps f U :=
  fun i e => Profile.reflects_maps k (h i e)

variable (l)

lemma Symmetric.push [F.LExact] (h : T.Symmetric) : (T.push l).Symmetric := by
  intro u f hf
  obtain ⟨a,r,t,k⟩ := h u f hf
  have w := (l.rel_mapIso l a).hom
  exact ⟨l.mapIso l a, fun _ _ hi => (r hi).push w, t, fun i e d => (k i e d).push w⟩

variable [F.Exact] (hF : F.Linear R.k.toScalars S.k.toScalars)

lemma Diagonal.push [EP.EulerAPI] [F.Scaling] {u : Pattern σ} {m : Model E R s A}
    (d : Diagonal u m) : Diagonal u (m.push l hF) := by
  intro x
  obtain ⟨c,hc⟩ := F.exists_scales
  rw [Model.push_euler _ _ _ hc, EP.Poly.smul_apply, d, l.vol_of_scales hc, mul_assoc]

variable [MarkAPI]

lemma Fits.push {u : Pattern σ} {m : Model E R s A}
    (h : T.Fits u m) : (T.push l).Fits u (m.push l hF) := by
  intro e i hi
  rw [Model.push_profile, h hi]
  rfl

include hF

lemma Strong.push [EP.EulerAPI] [F.Scaling] (h : T.Strong) : (T.push l).Strong where
  symmetric := h.symmetric.push l
  diag u := by
    obtain ⟨m,hm,d⟩ := h.diag u
    exact ⟨_,hm.push l hF,d.push l hF⟩

lemma gen_push {u} {P : Cuts ι A} {k} (h : T.atoms.Gen u P k) :
    (T.push l).atoms.Gen u ((l.copies ι).cut P) k := by
  induction h with
  | atom a =>
    obtain ⟨m,r,hm,hr,hk,rfl⟩ := a
    exact .atom ⟨_,r,hm.push l hF,hr,hk,m.push_kernel l hF r⟩
  | bot => rw [AddFun.Link.cut_bot]; exact .bot
  | top => rw [AddFun.Link.cut_top]; exact .top
  | meet _ _ d p q => rw [push_meet]; exact .meet p q d
  | join _ _ d p q => rw [push_join]; exact .join p q d

end Tape

class PushLaw : Prop where
  label {R S : RankStage} {F : AddFun R.C S.C} [F.Exact] [F.Scaling]
      {A : R.C.Obj} {X : S.C.Obj} (l : F.Link A X)
      {E : Geo} {σ : Type} [Countable σ] {T : Tape E R σ A} {x y} :
    F.Linear R.k.toScalars S.k.toScalars → T.Realizes →
    T.atoms.ReadingLaw x → (T.push l).atoms.ReadingLaw y →
    l.label x = y

theorem pushLaw [GoodCompact] [WProp] [MarkAPI] [LexPSD] : PushLaw where
  label {R S F} _ _ {A X} l {E σ} _ {T x y} hF t hx hy := by
    suffices h : x.Push l.cut y from h.eq_push'.symm
    obtain ⟨c,hc⟩ := F.exists_scales
    refine push_of_readings t.rich hc.nonneg (fun k hk => ?_)
    obtain ⟨I,_,u,P,_,g⟩ := hk ∅
    exact ⟨I,inferInstance,g.nonempty,P,_,hx g,hy (Tape.gen_push l hF g),
           fun q => (push_err l hc P q).le⟩

namespace Tape.Strong

variable [Publisher] [PushLaw] [Countable σ] [Countable τ] [F.Exact] [F.Scaling]
variable {T : Tape E R σ A} (hF : F.Linear R.k.toScalars S.k.toScalars)
include hF

lemma label_push_eq {U : Tape E S σ X} (t : T.Strong) (u : U.Strong)
    (h : T.push l = U) :
    l.label t.label = u.label :=
  PushLaw.label l hF t.realizes t.reading (by rw [h]; exact u.reading)

lemma label_slot {U : Tape E S τ X} {k : σ → τ} (t : T.Strong) (u : U.Strong)
    (h : T.push l = U.res k) :
    l.label t.label = u.label.map (·.res k) :=
  PushLaw.label l hF t.realizes t.reading (by rw [h]; exact reading_res u.reading k)

end Tape.Strong

/-! ## Cylinders of profiles -/
end OAI.NumberTheory.BSD.C06.Frame

namespace OAI.NumberTheory.BSD.C06.Frame.Profile

open Copy

variable {C D : Stage}
variable {X Y Z : C.Obj} {x y : D.Obj} {ι : Type} [Finite ι]
variable {p : Profile X} {q : Profile Y}

lemma matches_of_maps {a : X ≅ₒ Y} (h : p.Maps a.hom q) (k : q.Maps a.symm.hom p) :
    p.Matches a.hom q := by
  apply matches_of_cut
  intro I _ e r
  refine le_antisymm (h e r) (((arrow I a.hom).comap_mono (k e r)).trans ?_)
  rw [← Hom.comp_comap, ← arrow_comp]
  simp
  exact le_rfl

/-- A presentation of one entry of a profile. -/
def Shows (p : Profile X) (e : Edge) (r : Row ι) (v : ι → (Y ⟶ₒ X)) : Prop :=
  p.cut e r = (Hom.pi v).range

lemma exists_shows (p : Profile X) (e) (r : Row ι) :
    ∃ W : C.Obj, ∃ v : ι → (W ⟶ₒ X), p.Shows e r v :=
  ⟨_,fun i => eval (fun _ => X) i ∘ₒ (p.cut e r).incl,Cut.range_incl _ |>.symm⟩

variable {e : Edge} {r : Row ι}

lemma Shows.le {U V : C.Obj} {v : ι → (U ⟶ₒ X)} {w : ι → (V ⟶ₒ Y)} {f : X ⟶ₒ Y}
    (h : p.Shows e r v) (k : q.Shows e r w) (b : U ⟶ₒ V)
    (sq : ∀ i, f ∘ₒ v i = w i ∘ₒ b) :
    p.cut e r ≤ (arrow ι f).comap (q.cut e r) := by
  rw [h, k]
  intro z hz
  obtain ⟨z',rfl⟩ := Hom.mem_range.mp hz
  exact Hom.mem_range.mpr ⟨b z', funext fun i => DFunLike.congr_fun (sq i).symm z'⟩

lemma Shows.eq {v : ι → (Y ⟶ₒ X)} {p' : Profile X}
    (h : p.Shows e r v) (k : p'.Shows e r v) :
    p.cut e r = p'.cut e r := h.trans k.symm

variable {v : ι → (Y ⟶ₒ X)}

lemma Shows.push {F : AddFun C D} [F.RExact] {l : F.Link X x}
    (h : p.Shows e r v) (m : F.Link Y y)
    {w} (rel : ∀ i, m.relHom l (v i) (w i)) :
    (p.push l).Shows e r w := by
  refine (p.push_rel l e r).unique ?_
  rw [h]
  exact (AddFun.Link.rel_pi rel).range

variable [C.Tensor]

abbrev left (p : Profile X) (Z : C.Obj) : Profile (X ⊗ₒ Z) :=
  p.push (Z.tensRight.root X)

abbrev right (p : Profile X) (Z : C.Obj) : Profile (Z ⊗ₒ X) :=
  p.push (Z.tensLeft.root X)

lemma Shows.left (h : p.Shows e r v) (Z : C.Obj) :
    (p.left Z).Shows e r (fun i => v i ⊗ₕ Z.id) :=
  h.push (Z.tensRight.root Y) fun _ => Z.tensRight.root_rel_map _

lemma Shows.right (h : p.Shows e r v) (Z : C.Obj) :
    (p.right Z).Shows e r (fun i => Z.id ⊗ₕ v i) :=
  h.push (Z.tensLeft.root Y) fun _ => Z.tensLeft.root_rel_map _

lemma maps_left (p : Profile X) (g : Y ⟶ₒ Z) :
    (p.left Y).Maps (X.id ⊗ₕ g) (p.left Z) := by
  intro I _ b r
  obtain ⟨U,v,h⟩ := p.exists_shows b r
  exact (h.left Y).le (h.left Z) (U.id ⊗ₕ g) fun _ => by simp

lemma maps_right (p : Profile X) (g : Y ⟶ₒ Z) :
    (p.right Y).Maps (g ⊗ₕ X.id) (p.right Z) := by
  intro I _ b r
  obtain ⟨U,v,h⟩ := p.exists_shows b r
  exact (h.right Y).le (h.right Z) (g ⊗ₕ U.id) fun _ => by simp

variable {W : C.Obj} {f : X ⟶ₒ Y}

lemma Maps.left (h : p.Maps f q) (g : Z ⟶ₒ W) :
    (p.left Z).Maps (f ⊗ₕ g) (q.left W) := by
  have k : (p.left Z).Maps (f ⊗ₕ Z.id) (q.left Z) := h.push (Z.tensRight.root_rel_map _)
  rw [show f ⊗ₕ g = Y.id ⊗ₕ g ∘ₒ f ⊗ₕ Z.id by simp]
  intro I _ b r z hz
  exact q.maps_left g b r (k b r hz)

lemma Maps.right (h : p.Maps f q) (g : Z ⟶ₒ W) :
    (p.right Z).Maps (g ⊗ₕ f) (q.right W) := by
  have k : (p.right Z).Maps (Z.id ⊗ₕ f) (q.right Z) := h.push (Z.tensLeft.root_rel_map _)
  rw [show g ⊗ₕ f = g ⊗ₕ Y.id ∘ₒ Z.id ⊗ₕ f by simp]
  intro I _ b r z hz
  exact q.maps_right g b r (k b r hz)

lemma Matches.left {a : X ≅ₒ Y} (h : p.Matches a.hom q) (b : Z ≅ₒ W) :
    (p.left Z).Matches (a.tens b).hom (q.left W) := by
  apply matches_of_maps
  · exact Maps.left h.maps b.hom
  · rw [Iso.tens_symm]
    exact Maps.left h.symm.maps b.symm.hom

lemma Matches.right {a : X ≅ₒ Y} (h : p.Matches a.hom q) (b : Z ≅ₒ W) :
    (p.right Z).Matches (b.tens a).hom (q.right W) := by
  apply matches_of_maps
  · exact Maps.right h.maps b.hom
  · rw [Iso.tens_symm]
    exact Maps.right h.symm.maps b.symm.hom

lemma maps_assoc_mid (X : C.Obj) (q : Profile Y) (Z : C.Obj) :
    ((q.right X).left Z).Maps (X.assoc Y Z).hom ((q.left Z).right X) := by
  intro I _ b r
  obtain ⟨U,v,h⟩ := q.exists_shows b r
  exact ((h.right X).left Z).le ((h.left Z).right X) (X.assoc U Z).hom
    fun _ => assoc_nat X.id _ Z.id

lemma maps_assoc_last (X Y : C.Obj) (q : Profile Z) :
    (q.right (X ⊗ₒ Y)).Maps (X.assoc Y Z).hom ((q.right Y).right X) := by
  intro I _ b r
  obtain ⟨U,v,h⟩ := q.exists_shows b r
  refine (h.right _).le ((h.right Y).right X) (X.assoc Y U).hom fun i => ?_
  simpa only [id_tens_id] using assoc_nat X.id Y.id (v i)

lemma maps_braid_right (X : C.Obj) (q : Profile Y) :
    (q.right X).Maps (X.braid Y).hom (q.left X) := by
  intro I _ b r
  obtain ⟨U,v,h⟩ := q.exists_shows b r
  exact (h.right X).le (h.left X) (X.braid U).hom fun _ => braid_nat X.id _

variable [D.Tensor] {F : AddFun C D} [F.Monoidal] [F.RExact]

lemma push_left (p : Profile X) (l : F.Link X x) (m : F.Link Y y) :
    (p.left Y).push (l.tens m) = (p.push l).left y := by
  apply ext
  intro I _ b r
  obtain ⟨U,v,h⟩ := p.exists_shows b r
  have sq := fun i => (F.root U).rel_map l (v i)
  exact ((h.left Y).push ((F.root U).tens m) (fun i => (sq i).tens m.rel_id)).eq
    ((h.push _ sq).left y)

lemma push_right (p : Profile X) (l : F.Link X x) (m : F.Link Y y) :
    (p.right Y).push (m.tens l) = (p.push l).right y := by
  apply ext
  intro I _ b r
  obtain ⟨U,v,h⟩ := p.exists_shows b r
  have sq := fun i => (F.root U).rel_map l (v i)
  exact ((h.right Y).push (m.tens (F.root U)) (fun i => m.rel_id.tens (sq i))).eq
    ((h.push _ sq).right y)

end OAI.NumberTheory.BSD.C06.Frame.Profile

namespace OAI.NumberTheory.BSD.C06.Frame

variable {E : Geo} {R : RankStage} {σ τ : Type} {A B : R.C.Obj}

lemma Model.exists_scale [EP.EulerAPI] {s} (m : Model E R s A) (c : ℝ) (hc : 0 < c) :
    ∃ (B : R.C.Obj) (p : Model E R s B), B.vol = c * A.vol ∧ p.euler = c • m.euler := by
  obtain ⟨Z,rfl⟩ := R.realize c hc
  exact ⟨_, m.push (Z.tensLeft.root A) (R.k.tensLeft_linear Z),
    Z.scales_tensLeft.vol_obj A, m.push_euler _ _ Z.scales_tensLeft⟩

namespace Tape

abbrev left (T : Tape E R σ A) (Z : R.C.Obj) : Tape E R σ (A ⊗ₒ Z) :=
  T.push (Z.tensRight.root A)

abbrev right (T : Tape E R σ A) (Z : R.C.Obj) : Tape E R σ (Z ⊗ₒ A) :=
  T.push (Z.tensLeft.root A)

namespace Strong

variable {T : Tape E R σ A}

lemma left [EP.EulerAPI] [MarkAPI] (t : T.Strong) (Z : R.C.Obj) :
    (T.left Z).Strong :=
  t.push _ (R.k.tensRight_linear Z)

lemma right [EP.EulerAPI] [MarkAPI] (t : T.Strong) (Z : R.C.Obj) :
    (T.right Z).Strong :=
  t.push _ (R.k.tensLeft_linear Z)

variable [Publisher] [PushLaw] [Countable σ] [Countable τ]

lemma label_left_slot (t : T.Strong) {U : Tape E R τ (A ⊗ₒ B)} (u : U.Strong) {k : σ → τ}
    (h : T.left B = U.res k) :
    t.label.left B = u.label.map (·.res k) := by
  rw [Label.left, ← AddFun.root_label]
  exact t.label_slot (R.k.tensRight_linear B) u h

lemma label_right_slot (t : T.Strong) {U : Tape E R τ (B ⊗ₒ A)} (u : U.Strong) {k : σ → τ}
    (h : T.right B = U.res k) :
    t.label.right B = u.label.map (·.res k) := by
  rw [Label.right, ← AddFun.root_label]
  exact t.label_slot (R.k.tensLeft_linear B) u h

lemma label_right [EP.EulerAPI] [MarkAPI] (t : T.Strong) (Z : R.C.Obj) :
    (t.right Z).label = t.label.right Z := by
  rw [Label.right, ← AddFun.root_label]
  exact (t.label_push_eq (R.k.tensLeft_linear Z) _ rfl).symm

end Strong
end Tape
end OAI.NumberTheory.BSD.C06.Frame
