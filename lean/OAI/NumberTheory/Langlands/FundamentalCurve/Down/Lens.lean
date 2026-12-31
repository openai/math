module

public import OAI.NumberTheory.Langlands.AFBasic

/-! Additive functor windows and their cut images. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped Ac

variable {C D : Ac} {X Y Z W : C} {X' Y' Z' W' : D} {F : AF C D}

/-- Viewing `X` through functor `F` as target `Y`. -/
@[ext] structure Lens (F : AF C D) (X : C) (Y : D) where
  i : IsoA (F X) Y

namespace Lens

variable (x : Lens F X X') (y : Lens F Y Y') (z : Lens F Z Z') (w : Lens F W W')

def send (f : Mor X Y) : Mor X' Y' := x.i.inv ≫ₐ F.map f ≫ₐ y.i.hom

theorem commute (f : Mor X Y) :
    x.i.hom ≫ₐ x.send y f = F.map f ≫ₐ y.i.hom := by simp [send]

@[simp] theorem send_aid : x.send x (aid X) = aid X' := by simp [send]

theorem send_seq (f : Mor X Y) (g : Mor Y Z) :
    x.send z (f ≫ₐ g) = x.send y f ≫ₐ y.send z g := by simp [send]

@[simp] theorem send_add (f g : Mor X Y) :
    x.send y (f+g) = x.send y f + x.send y g := by simp [send, Mor.add_seq, Mor.seq_add]

@[simp] theorem send_zero : x.send y 0 = 0 := by simp [send]

def zero (F : AF C D) : Lens F 0 0 := ⟨F.zeroIso⟩

def plus : Lens F (bip X Y) (bip X' Y') :=
  ⟨(F.bipIso X Y).trans (bip.iso x.i y.i)⟩

@[simp] theorem send_inl : x.send (x.plus y) bip.inl = bip.inl := by
  simp [send,plus,bip.iso]

@[simp] theorem send_fst : (x.plus y).send x bip.fst = bip.fst := by
  simp [send,plus,bip.iso]

@[simp] theorem send_inr : y.send (x.plus y) bip.inr = bip.inr := by
  simp [send,plus,bip.iso]

@[simp] theorem send_snd : (x.plus y).send y bip.snd = bip.snd := by
  simp [send,plus,bip.iso]

@[simp] theorem send_lift (f : Mor X Y) (g : Mor X Z) :
    x.send (y.plus z) (bip.lift f g) = bip.lift (x.send y f) (x.send z g) := by
  rw [bip.lift,send_add,x.send_seq y,x.send_seq z,send_inl,send_inr]; rfl

@[simp] theorem send_desc (f : Mor Y X) (g : Mor Z X) :
    (y.plus z).send x (bip.desc f g) = bip.desc (y.send x f) (z.send x g) := by
  rw [bip.desc,send_add,(y.plus z).send_seq y,(y.plus z).send_seq z,send_fst,send_snd]; rfl

@[simp] theorem send_map (f : Mor X Y) (g : Mor Z W) :
    (x.plus z).send (y.plus w) (bip.map f g) = bip.map (x.send y f) (z.send w g) := by
  rw [bip.map,send_lift,(x.plus z).send_seq x,(x.plus z).send_seq z,send_fst,send_snd]; rfl

@[simp] theorem send_swap :
    (x.plus y).send (y.plus x) (bip.swap X Y).hom = (bip.swap X' Y').hom := by
  simp [bip.swap]

@[simp] theorem send_assoc :
    ((x.plus y).plus z).send (x.plus (y.plus z)) (bip.assoc X Y Z).hom =
      (bip.assoc X' Y' Z').hom := by
  simp [bip.assoc, ((x.plus y).plus z).send_seq (x.plus y)]

variable {E : Ac} {H : AF D E} {X'' Y'' : E}
  (x' : Lens H X' X'') (y' : Lens H Y' Y'')

def seq : Lens (F.seq H) X X'' := ⟨(H.iso x.i).trans x'.i⟩

theorem seq_send (f : Mor X Y) :
    (x.seq x').send (y.seq y') f = x'.send y' (x.send y f) := by
  simp [seq, send, AF.seq, AF.iso]

private theorem fst :
    (x.plus y).i.hom ≫ₐ bip.fst = F.map bip.fst ≫ₐ x.i.hom := by
  simpa only [send_fst] using (x.plus y).commute x bip.fst

private theorem snd :
    (x.plus y).i.hom ≫ₐ bip.snd = F.map bip.snd ≫ₐ y.i.hom := by
  simpa only [send_snd] using (x.plus y).commute y bip.snd

theorem seq_plus :
    (x.plus y).seq (x'.plus y') = (x.seq x').plus (y.seq y') := by
  apply Lens.ext
  apply IsoA.ext
  apply bip.ext_in
  · simpa only [fst, seq_send, send_fst] using
      ((x.plus y).seq (x'.plus y')).commute (x.seq x') bip.fst
  · simpa only [snd, seq_send, send_snd] using
      ((x.plus y).seq (x'.plus y')).commute (y.seq y') bip.snd

theorem seq_zero (F : AF C D) (H : AF D E) :
    (zero F).seq (zero H) = zero (F.seq H) := by
  apply Lens.ext
  apply IsoA.ext
  exact ((IsZeroA.zero E).eq_to _).trans ((IsZeroA.zero E).eq_to _).symm

variable [Abel C] [Abel D]

/-- Cut as seen through x. -/
def cut (S : Sb X) := x.i.hom.push (F.sub S)

theorem cut_mono : Monotone x.cut :=
  x.i.sub.monotone.comp F.sub_mono

@[simp] theorem cut_bot : x.cut ⊥ = ⊥ := by simp [cut]

@[simp] theorem cut_top : x.cut ⊤ = ⊤ := by
  rw [cut, AF.sub_top]
  exact x.i.sub.map_top

theorem cut_le (h : F.Faithful) {S T} : x.cut S ≤ x.cut T ↔ S ≤ T := by
  rw [cut,cut,x.i.hom_monic.push_le_push,h.sub_le_sub]

theorem cut_injective (h : F.Faithful) : Function.Injective x.cut :=
  x.i.sub.injective.comp h.sub_injective

variable (h : F.Exact)
include h

theorem cut_sup (S T) : x.cut (S ⊔ T) = x.cut S ⊔ x.cut T := by
  rw [cut,h.sub_sup]
  exact x.i.sub.map_sup _ _

theorem cut_inf (S T) : x.cut (S ⊓ T) = x.cut S ⊓ x.cut T := by
  rw [cut,h.sub_inf]
  exact x.i.sub.map_inf _ _

theorem cut_push (f : Mor X Y) (S) :
    y.cut (f.push S) = (x.send y f).push (x.cut S) := by
  rw [cut,cut,h.sub_push, ← Mor.seq_push, ← Mor.seq_push, commute]

theorem cut_pull (f : Mor X Y) (T) :
    x.cut (f.pull T) = (x.send y f).pull (y.cut T) := by
  apply x.i.hom_epic.pull_injective
  rw [cut,x.i.hom_monic.pull_push,h.sub_pull,← Mor.seq_pull,commute,Mor.seq_pull,
    cut,y.i.hom_monic.pull_push]

theorem cut_prod (S : Sb X) (T : Sb Y) : (x.plus y).cut (S.prod T) = (x.cut S).prod (y.cut T) := by
  rw [Sb.prod, cut_inf _ h,(x.plus y).cut_pull x h,(x.plus y).cut_pull y h,
    send_fst,send_snd]; rfl

theorem cut_range (f : Mor X Y) : y.cut f.range = (x.send y f).range := by
  rw [← Mor.push_top,x.cut_push y h,cut_top,Mor.push_top]

theorem cut_graph (f : Mor X Y) : (x.plus y).cut f.graph = (x.send y f).graph := by
  rw [← bip.range_graph,x.cut_range (x.plus y) h, send_lift,send_aid,bip.range_graph]

omit h in
theorem cut_seq [Abel E] (k : H.Exact) (S) :
    (x.seq x').cut S = x'.cut (x.cut S) := by
  rw [cut,k.rightExact.seq_sub]
  change (H.map x.i.hom ≫ₐ x'.i.hom).push _ = _
  rw [Mor.seq_push,cut,cut,k.sub_push]

end Lens
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens

open scoped Ac
open bip

variable {G D : Ac} [Abel G] [Abel D] {F : AF G D}
  {X Y : G} {X' Y' : D} (x : Lens F X X') (y : Lens F Y Y')

private theorem criterion (U : Sb (bip X Y)) :
    U.IsGraph ↔ bip.fst.push U = ⊤ ∧ inr.pull U = ⊥ := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := h.exists_graph
    constructor
    · apply top_unique
      intro x _
      exact Mor.mem_push.mpr ⟨pair x (f x), by simp, by simp⟩
    · apply bot_unique
      intro y hy
      simpa [eq_comm] using hy
  · rintro ⟨p, r⟩ x
    obtain ⟨v, hv, rfl⟩ := Mor.mem_push.mp (show x ∈ bip.fst.push U by simp [p])
    refine ⟨bip.snd.act v, by simpa using hv, fun y hy => ?_⟩
    suffices y - bip.snd.act v ∈ inr.pull U by
      rw [r, Sb.mem_bot] at this; exact sub_eq_zero.mp this
    rw [Mor.mem_pull]
    have e : (inr : Mor Y (bip X Y)).act (y - bip.snd.act v) = pair (bip.fst.act v) y - v := by
      apply (Function.LeftInverse.injective (g := fun p : El X × El Y => pair p.1 p.2)
        (f := fun t => (bip.fst.act t, bip.snd.act t)) (fun _ => pair_eta _))
      simp
    rw [e]
    exact U.sub_mem hy hv

theorem exists_send (h : F.Exact) (m : F.Faithful) (g : Mor X' Y') {U}
    (e : (x.plus y).cut U = g.graph) : ∃ f, x.send y f = g := by
  have gd := (criterion _).mp (Sb.isGraph_graph g)
  have u : U.IsGraph := by
    refine (criterion U).mpr ⟨x.cut_injective m ?_, y.cut_injective m ?_⟩
    · rw [(x.plus y).cut_push x h, send_fst, e, cut_top]; exact gd.1
    · rw [y.cut_pull (x.plus y) h, send_inr, e, cut_bot]; exact gd.2
  obtain ⟨f, rfl⟩ := u.exists_graph
  rw [x.cut_graph y h] at e
  exact ⟨f, Mor.graph_injective e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down.Lens
