module

public import OAI.NumberTheory.Langlands.Sounds
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Alcove.Low
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution

/-!
# Resolution for P5 shapes

Rotation of folds acts by genuine quake rotation (including tags).
Exchange is just switching sides. Thus the combinatorial reachability
results give resolution for the shapes used for P5.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications FieldSetup Scope Quake

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  {p : Nat.Primes} (l : g.setup.Scope p) (J : g.d.Leg → Bool)

/-- The quake from a single fold with limiting tags for J. -/
def chime (f : Fold g.d.Leg) : l.Quake :=
  ⟨g.shape l f f, g.tones p (f.limiting J)⟩

lemma rotateAt {f f' : Fold g.d.Leg} {i m}
    (hf : f.order = m ++ [i]) (hf' : f'.order = i :: m)
    (hi : f'.turn i = f.turn i + 1)
    (hj : ∀ j, j ≠ i → f'.turn j = f.turn j) :
    Quake.Rotate i (g.chime l J f) false (g.chime l J f') false where
  shape := {
    order := ⟨_,hf,hf'⟩
    step_i := by
      change (g.d.turned _ _ _).toStep _ = ((g.d.turned _ _ _).toStep _).map _
      rw [Lists.turned,hi,add_comm,zpow_add,zpow_one]
      rfl
    step_leg j h := by
      change (g.d.turned _ _ _).toStep _ = (g.d.turned _ _ _).toStep _
      rw [Lists.turned,Lists.turned,hj j h]
  }
  tag_i := by
    change Coil.hue p (f'.limiting J i) = Tag.F 1 (Coil.hue p (f.limiting J i))
    rw [Fold.limiting,Fold.limiting,hi]
    split
    · exact (Tag.F_residual _).symm
    · rw [add_comm]; exact Tag.F_add ..
  tag_leg j h := by
    change Coil.hue p (f'.limiting J j) = Coil.hue p (f.limiting J j)
    rw [Fold.limiting,Fold.limiting,hj j h]
  tag_aux i := Fin.elim0 i

lemma pass_reaches {f f' : Fold g.d.Leg} (h : Fold.Pass J f f') :
    Reaches (g.chime l J f) false (g.chime l J f') false := by
  obtain ⟨he,a,i,j,b,e,e',hne⟩ := h
  let q : l.Quake := ⟨g.shape l f f', (g.chime l J f).tag⟩
  refine .trans (r:=q) (t:=false) (.same ⟨rfl,rfl,rfl⟩) ?_
  have op : q.Open :=
    Or.inr ⟨i,j,⟨_,_,e,e'⟩,hue_distinct_of _ _ (tones_inl ..) (tones_inl ..) hne⟩
  refine .trans (t:=true) (.switch op) (.same ⟨rfl,?_,?_⟩)
  · funext k
    change (g.d.turned _ f.turn _).toStep _ = (g.d.turned _ f'.turn _).toStep _
    rw [he]
  · change g.tones p _ = g.tones p _
    congr 1
    funext k
    rw [Fold.limiting,Fold.limiting,he]

theorem reaches {f f' : Fold g.d.Leg} (h : Fold.Reach J f f') :
    Reaches (g.chime l J f) false (g.chime l J f') false := by
  induction h with
  | rel _ _ h =>
    rcases h with ⟨_,_,a,b,c,d⟩ | h
    · exact .rotate (g.rotateAt l J a b c d)
    · exact g.pass_reaches l J h
  | refl => exact .refl ..
  | symm _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ ih ih' => exact .trans ih ih'

lemma copies_pos (e) : 0 < g.d.copies e :=
  Nat.mul_pos (NeZero.pos _) g.d.L_pos

lemma slot_arranged (z : g.setup.clock.Panel → StringTag p) :
    (⟨g.slot l,z⟩ : l.Quake).Arranged false g.d.cold g.d.copies := by
  have h i : g.d.turned l.perm (g.d.highFold 0).turn i = g.d.letter i :=
    Lists.turned_of_zero (by simp)
  obtain ⟨a,b⟩ := Lists.high_groups panel _ h
  exact ⟨a,b,g.copies_pos,fun _ => rfl⟩

lemma slot_resolved (z) : (⟨g.slot l,z⟩ : l.Quake).Resolved :=
  ⟨_,_,_,_,.refl ..,g.slot_arranged ..⟩

lemma chime_base (f) :
    g.chime l (fun _ => false) f = ⟨g.shape l f f,g.tags p f.turn⟩ :=
  Quake.ext rfl (congrArg (g.tones p) (funext fun _ => rfl))

lemma alcove_resolved (f r) (h : g.d.Alcove f) :
    (⟨g.shape l f r,g.tags p f.turn⟩ : l.Quake).Resolved := by
  have e := g.reaches l _ h.reach
  rw [chime_base] at e
  exact ⟨_,_,_,_,.trans (r:=⟨g.shape l f f,g.tags p f.turn⟩) (t:=false) (.same ⟨rfl,rfl,rfl⟩) e,g.slot_arranged ..⟩

lemma aligned_arranged (f) (h : g.d.Aligned J l.perm f) (hg : g.d.GoodHist J) :
    (g.chime l J f).Arranged false J g.d.copies :=
  ⟨(h.groups panel hg).1,(h.groups panel hg).2,g.copies_pos,fun _ => rfl⟩

lemma aligned_lit (f) (h : g.d.Aligned J l.perm f) :
    (g.chime l J f).Lit J (Coil.beta p) where
  full := ⟨_,_,rfl,Tilt.norm_pFlat _⟩
  leg i := by
    change Coil.hue p (f.limiting J i) = _
    unfold Fold.limiting
    cases e : J i
    · rw [h.passive_zero i e]; exact Tag.F_zero _
    · rfl
  aux i := Fin.elim0 i

lemma halo (f r) (ha : g.d.Aligns J l.perm f) :
    (⟨g.shape l f r, g.tones p (f.limiting J)⟩ : l.Quake).Halo := by
  obtain ⟨w,e,h⟩ := ha.aligned
  exact ⟨_,_,_,_,_,.trans (r:=g.chime l J f) (t:=false) (.same ⟨rfl,rfl,rfl⟩) (g.reaches l _ e),
    g.aligned_arranged _ _ _ h ha.good,g.aligned_lit _ _ _ h⟩

lemma slot_halo : (⟨g.slot l,g.lids p⟩ : l.Quake).Halo := by
  have h i : g.d.turned l.perm (g.d.highFold 0).turn i = g.d.letter i :=
    Lists.turned_of_zero (by simp)
  obtain ⟨w,e,a,_⟩ := Lists.high_aligned _ h
  have eq : g.lids p = g.tones p ((g.d.highFold 0).limiting g.d.hi) :=
    congrArg (g.tones p) (funext (fun i => by cases i <;> rfl))
  rw [eq]
  exact g.halo l _ _ _ ⟨g.d.goodHist_hi,w,e,a⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
