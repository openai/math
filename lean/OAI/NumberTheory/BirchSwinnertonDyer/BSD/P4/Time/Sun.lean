module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HardStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Grow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Abs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Clockwork


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open P2 P3.Vol BSD.Bound
variable {C : Context} (W : WX C)

/-- Short effective directed seam x → y. Time is
x time minus y time. -/
structure Crossing where
  x : W.I
  y : W.I
  ne : x ≠ y
  p : W.S
  nonneg : 0 ≤ p
  short : Seam.Short W.b.u p

/-- Sheaf notation in the exact real arch realization. -/
abbrev Daylit := Sh W.I W.T (Obj W.arch.Cat)

variable {W}

namespace Crossing
variable (e : Crossing W)

def cut : Cut W.T := LegTwist.edgeCut e.x e.y ⟨e.p,e.nonneg⟩

def rev : Crossing W where
  x := e.y
  y := e.x
  ne := e.ne.symm
  p := P2.rev e.p
  nonneg := rev_nonneg.mpr e.nonneg
  short := e.short.rev

lemma rev_cut : e.rev.cut = e.cut :=
  LegTwist.edgeCut_rev (P := W.P) (L := W.L) e.y e.x (S := W.S) ⟨e.p,e.nonneg⟩

def when (i : W.α) (x y : ℝ) : Prop :=
  x-y ∈ (e.p i).times

variable (w : W.α → Wrd W.I)

/-- Tray with the seam cut. -/
@[instance_reducible]
def tray : W.Tray := ⟨w,[e.cut]⟩

/-- Marker on the first axis. -/
@[instance_reducible]
def trayAt (a : Marker W.b.u) : W.Tray :=
  (e.tray w).cut (a.atCut e.x)

end Crossing

/-- Reading formulas at any section representative; in particular,
available when concentrated. -/
abbrev Sample (X : Daylit W) (d : W.T) (R : W.arch.Cat) :=
  RepBy ((Γ X).obj d) R

variable {X Y Z : Daylit W} {R S T : W.arch.Cat} {d b c : W.T}

namespace Sample
variable (r : Sample X d R) (s : Sample Y b S) (t : Sample Z c T)

def shot (i : W.α) (f : (Γ X).obj d ⟶ (Γ Y).obj b) :=
  (W.arch.eval i).map (r.send s f)

variable (i : W.α) (f g : (Γ X).obj d ⟶ (Γ Y).obj b)

lemma shot_id : r.shot r i (𝟙 _) = 𝟙 _ := by
  rw [shot, r.send_id, (W.arch.eval i).map_id]

lemma shot_zero : r.shot s i 0 = 0 := by
  rw [shot, r.send_zero, Functor.map_zero]

lemma shot_add : r.shot s i (f + g) = r.shot s i f + r.shot s i g := by
  rw [shot, r.send_add, Functor.map_add]
  rfl

lemma shot_sub : r.shot s i (f - g) = r.shot s i f - r.shot s i g := by
  rw [shot, r.send_sub, Functor.map_sub]
  rfl

lemma shot_comp (g : (Γ Y).obj b ⟶ (Γ Z).obj c) :
    r.shot t i (f ≫ g) = r.shot s i f ≫ s.shot t i g := by
  rw [shot,r.send_comp s,Functor.map_comp]
  rfl

lemma shot_ext (h : ∀ i, r.shot s i f = r.shot s i g) : f = g :=
  (r.send_inj s).mp (W.arch.eval_ext h)

/-- The operator seen by a sampled point of the slot. -/
def see (f : X ⟶ X) :
    End ((W.arch.eval i).obj R) :=
  r.shot r i ((Γmap f).app d)

lemma see_coeHom (f : X ⟶ X) :
    (r.see i f).coeHom = r.shot r i ((Γmap f).app d) := rfl

@[simp] lemma see_id : r.see i (𝟙 _) = 1 := by
  simp only [see, Γmap_id, NatTrans.id_app, shot_id]; rfl

@[simp] lemma see_zero : r.see i 0 = 0 := by
  simp only [see, Γmap_zero, NatTrans.app_zero, shot_zero]

@[simp] lemma see_add (f g : X ⟶ X) :
    r.see i (f+g) = r.see i f + r.see i g := by
  simp only [see, Γmap_add, NatTrans.app_add, shot_add]

@[simp] lemma see_sub (f g : X ⟶ X) :
    r.see i (f-g) = r.see i f - r.see i g := by
  rw [eq_sub_iff_add_eq, ← r.see_add, sub_add_cancel]

lemma see_comp (f g : X ⟶ X) :
    r.see i (f ≫ g) = r.see i g * r.see i f := by
  rw [see,Γmap_comp,NatTrans.comp_app,r.shot_comp r]
  rfl

lemma supported (f : X ⟶ X) :
    r.see i f ∈ W.arch.supportedRing i R :=
  W.arch.supported_eval i (r.send r _)

end Sample

namespace MarkCRT
variable {x y : W.I} (h : MarkCRT X)

/-- Absolute clockface. -/
def dial (m : Marked X x) (r : Sample X d R) (i : W.α) :
    Dial ((W.arch.eval i).obj R) where
  p U := r.see i (paint X x fun _ => U)
  top := by rw [h.paint_top m,r.see_id]
  compl U := by rw [h.paint_compl m (fun _ => U),r.see_sub,r.see_id]
  inter U V := by
    rw [Zone.inter_comm, h.paint_inter m (fun _ => V) (fun _ => U),r.see_comp]

def pane (m : Marked X x) (n : Marked X y) (r : Sample X d R) (i : W.α) :
    Pane ((W.arch.eval i).obj R) where
  x := h.dial m r i
  y := h.dial n r i
  commute U V := by
    simp only [dial, Commute, SemiconjBy, ← r.see_comp]
    rw [h.central m]

end MarkCRT

structure Sunlit (X : Daylit W) : Prop where
  light : W.b.Light
  pm : IsPMat W.rays X
  crt : MarkCRT X
  /-- A marker transfers along a seam on which we live. -/
  transfer (e : Crossing W) (k : QSlot.Killed X e.cut) : Marked X e.x → Marked X e.y
  see_paint {x} (m : Marked X x) {d R} (r : Sample X d R) (i : W.α) (U : W.α → Zone) :
    r.see i (Time.paint X x U) = (crt.dial m r i).p (U i)
  weighed {x} (m : Marked X x) {d R} (r : Sample X d R) :
    Dial.Weighed W.b.u (crt.dial m r)
  covers (e : Crossing W) (k : QSlot.Killed X e.cut)
      (m : Marked X e.x) (n : Marked X e.y) {d R} (r : Sample X d R) (i : W.α) :
    (crt.pane m n r i).Covers (e.when i)
  control (e : Crossing W) (k : QSlot.Killed X e.cut)
      (m : Marked X e.x) (n : Marked X e.y) {d R} (r : Sample X d R) :
    Pane.Controlled W.b.u (crt.pane m n r)

namespace Sunlit
variable {x y : W.I} (h : Sunlit X) (m : Marked X x)

include h

lemma marked_iff (e : Crossing W) (k : QSlot.Killed X e.cut) :
    Marked X e.x ↔ Marked X e.y :=
  ⟨h.transfer e k,h.transfer e.rev (by rw [e.rev_cut]; exact k)⟩

lemma supports {a : Marker W.b.u} (k : QSlot.Killed X (a.atCut x))
    (r : Sample X d R) (i : W.α) :
    (h.crt.dial (x:=x) ⟨a,k⟩ r i).Supports (fun t => t ∈ (a i).times) := by
  classical
  intro U f
  let V j := if i = j then U else ⊥
  rw [← show V i = U by simp [V], ← h.see_paint, h.crt.paint_empty k,r.see_zero]
  rintro j t m
  dsimp [V]
  split
  · subst j; exact f t m
  · exact id

lemma around (r : Sample X d R) :
    ∃ L, Lin W.b.u L ∧ ∀ i, (h.crt.dial m r i).Around (L i) := by
  obtain ⟨a,k⟩ := id m
  obtain ⟨L,l,g⟩ := a.radius
  exact ⟨L,l,fun i U e => h.supports k r i U (fun t b => e t (g i t b))⟩

lemma bounded (r : Sample X d R) (i : W.α) :
    (h.crt.dial m r i).Bounded := by
  obtain ⟨L,_,g⟩ := h.around m r
  exact ⟨_,g i⟩

lemma runs (r : Sample X d R) (i : W.α) :
    (h.crt.dial m r i).Runs :=
  (h.weighed m r).runs i (h.bounded m r i)

end Sunlit

/-- Criterion for relative projections. -/
structure Watches (X : Daylit W) (x y : W.I) : Prop where
  xmark : Marked X x
  ymark : Marked X y
  crossing : ∃ e : Crossing W, QSlot.Killed X e.cut ∧ e.x = x ∧ e.y = y

namespace Sunlit
variable {x y : W.I} (h : Sunlit X)

include h in
lemma watches (e : Crossing W) (k : QSlot.Killed X e.cut) (m : Marked X e.x) :
    Watches X e.x e.y :=
  ⟨m,h.transfer e k m,e,k,rfl,rfl⟩

variable (m : Watches X x y)

lemma controlled (r : Sample X d R) :
    Pane.Controlled W.b.u (h.crt.pane m.xmark m.ymark r) := by
  obtain ⟨e,k,rfl,rfl⟩ := m.crossing
  exact h.control e k _ _ r

lemma resolves (r : Sample X d R) (i : W.α) :
    (h.crt.pane m.xmark m.ymark r i).Resolves :=
  (h.controlled m r).resolves i

end Sunlit

@[reassoc] lemma Sample.square
    (r : Sample X d R) (s : Sample Y b S)
    {f : X ⟶ X} {g : Y ⟶ Y} {a : (Γ X).obj d ⟶ (Γ Y).obj b}
    (h : (Γmap f).app d ≫ a = a ≫ (Γmap g).app b) (i : W.α) :
    (r.see i f).coeHom ≫ r.shot s i a = r.shot s i a ≫ (s.see i g).coeHom := by
  rw [see_coeHom,see_coeHom,← r.shot_comp, ← r.shot_comp,h]

lemma Sample.of_square
    (r : Sample X d R) (s : Sample Y b S)
    {f : X ⟶ X} {g : Y ⟶ Y} {a : (Γ X).obj d ⟶ (Γ Y).obj b}
    (h : ∀ i, (r.see i f).coeHom ≫ r.shot s i a = r.shot s i a ≫ (s.see i g).coeHom) :
    (Γmap f).app d ≫ a = a ≫ (Γmap g).app b :=
  r.shot_ext s _ _ fun i => (r.shot_comp r _ _ _ _).trans
    ((h i).trans (r.shot_comp s _ _ _ _).symm)

namespace MarkCRT

variable (h : MarkCRT X) (k : MarkCRT Y) {x : W.I} (m : Marked X x) (n : Marked Y x)

lemma dial_rise (r : Sample X d R) (s : Sample X b S) (i : W.α) (a : d ⟶ b) :
    (h.dial m r i).Through (h.dial m s i) (r.shot s i ((Γ X).map a)) :=
  fun _ => r.square s ((Γmap _).naturality a).symm i

lemma dial_sat (r : Sample X d R) (s : Sample Y b S) (i : W.α)
    (f : Sat X Y c) (le : d+c ≤ b) :
    (h.dial m r i).Through (k.dial n s i) (r.shot s i (f.Γ.app d b le)) := by
  intro U
  have z := congrArg Sat.Γ (h.natural_sat k m n (fun _ => U) f)
  rw [Sat.Γ_prepend,Sat.Γ_append] at z
  exact r.square s (congrArg (fun a => Sat.app a d b le) z) i

lemma dial_hom (r : Sample X d R) (s : Sample Y d S) (i : W.α)
    (f : X ⟶ Y) :
    (h.dial m r i).Through (k.dial n s i) (r.shot s i ((Γmap f).app d)) := by
  intro U
  have z := congrArg Γmap (h.natural k m n (fun _ => U) f)
  rw [Γmap_comp, Γmap_comp] at z
  exact r.square s (NatTrans.congr_app z d) i

end MarkCRT
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
