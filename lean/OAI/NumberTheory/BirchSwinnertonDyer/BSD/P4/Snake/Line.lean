module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Faces

/-!
# Appearance of positive faces in physical slots

A `Line` runs through some list of positive positions on one voice.
It yields a positive system (from a deck) and physical faces (from
a player). After recording, the system faces are identified with
the physical faces.

The physical faces arrows are Sat (`face`), at the actual change
of bias, defined using restriction to rays followed by `glide`
(= wire unless position stays put). This formula applies to arbitrary
formal pitch or actual pitches paying the transition.

For dependent comparisons where the apex may not change,
use `glide` directly — generalize out the ray lists and chosen
vertex (so you can case split on `x=y`).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


set_option maxHeartbeats 30000
variable {K K' : Finset ℝ} {z a : ℝ}
variable {F G : List (Edge ℝ)}

lemma lit_rays (u : K ⊆ s) (i : Faces K) : Lit s (rays i) := by
  rintro ⟨x,y⟩ h
  obtain ⟨h,rfl⟩ := mem_rays.mp h
  exact ⟨u (fringe_in _ h),u (apex_in i),(mem_fringe.mp h).2⟩

/-- A line of positive transitions. -/
structure Line (T : Theme) (o : Voice) (K : Finset ℝ) where
  pos : K ⊆ T.posLists
  here : K ⊆ o.axes T
  v {x : ℝ} : x ∈ K → State T (o.axes T)
  run {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) (h : x < y) : Run (x,y) (v hx) (v hy)
  arity {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) : (v hx).arity = (v hy).arity


namespace Line

abbrev single (u : K ⊆ T.posLists) (h : K ⊆ o.axes T) : Line T o K where
  pos := u
  here := h
  v hx := .pos ⟨u hx,h hx⟩
  run _ _ := .pos
  arity _ _ := rfl

abbrev b : Line T .b T.B := single T.B_pos (Finset.Subset.refl _)
abbrev l : Line T .l T.L := single T.L_pos (Finset.Subset.refl _)
abbrev joint : Line T .joint T.posLists := single (Finset.Subset.refl _) T.pos_all

abbrev ba (ha : a ∈ T.A) : Line T .ba T.B where
  pos := T.B_pos
  here := T.B_BA
  v hi := .ba' hi ha
  run _ _ := .baB
  arity _ _ := rfl

abbrev al (ha : a ∈ T.A) : Line T .al T.L where
  pos := T.L_pos
  here := T.L_AL
  v hx := .al' ha hx
  run _ _ := .alL
  arity _ _ := rfl

variable (l : Line T o K)

abbrev sub (u : K' ⊆ K) : Line T o K' where
  pos := u.trans l.pos
  here := u.trans l.here
  v hx := l.v (u hx)
  run _ _ := l.run _ _
  arity _ _ := l.arity _ _

include l in
lemma guard : T.scene.Tri K :=
  fun _ _ _ a b c => T.pos_guard (l.pos a) (l.pos b) (l.pos c)

variable (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)

lemma bend : Bend (l.v hx).arity (l.v hy).arity (l.v hz).arity := by
  rw [l.arity hx hy]; exact .first

abbrev tip (i : Faces K) := l.v (apex_in i)

include l in
lemma lit (i : Faces K) : Lit (o.axes T) (rays i) := lit_rays l.here _

end Line

abbrev Deck.line {A : Type*} [Category* A] [Abelian A]
    (D : Deck T (o.axes T) A) (l : Line T o K) : PosSys T.scene A K where
  v hx := D.v (l.v hx)
  t hx hy h := D.play (l.run hx hy h)
  guard := l.guard
  tri hx hy hz a b _ _ _ _ :=
    D.tri (.horn (l.guard hx hy hz a b)) (l.bend hx hy hz)

namespace Perf.Player
variable {X : Perf C T v u} (D : X.Player o)
variable (l : Line T o K)

section
variable (hx : x ∈ K) (hy : y ∈ K)

def still {σ τ} (h : σ = τ) :
    Sat (D.stave σ F) (D.stave τ F) (X.bias τ - X.bias σ) := by
  subst τ
  exact (Sat.id _).relax (sub_self _).ge

def glide (h : x ≤ y) (p : x < y → T.scene.Covers F [(x,y)]) :
    Sat (D.stave (l.v hx) F) (D.stave (l.v hy) F)
      (X.bias (l.v hy) - X.bias (l.v hx)) :=
  if t : x < y then
    (D.playOn (l.run hx hy t) (p t)).relax (X.bias_sub o (l.run hx hy t)).ge
  else D.still (by obtain rfl := h.eq_of_not_lt t; rfl)

lemma glide_self (p : x < x → T.scene.Covers F [(x,x)]) :
    D.glide l hx hx le_rfl p = (Sat.id _).relax (sub_self _).ge := by
  rw [glide,dite_eq_right (lt_irrefl _)]; rfl

variable (h : x ≤ y) (p : x < y → T.scene.Covers F [(x,y)])

lemma glide_lt (t : x < y) :
    D.glide l hx hy t.le p =
      (D.playOn (l.run hx hy t) (p t)).relax (X.bias_sub o (l.run hx hy t)).ge := by
  rw [glide,dite_eq_left t]

lemma glide_comp (hz : z ∈ K) (k : y ≤ z)
    (q : y < z → T.scene.Covers F [(y,z)])
    (r : x < z → T.scene.Covers F [(x,z)]) :
    (D.glide l hx hy h p).comp (D.glide l hy hz k q) =
      (D.glide l hx hz (h.trans k) r).relax (by apply le_of_eq; abel) := by
  rcases h.eq_or_lt with rfl|a
  · rw [glide_self,Sat.relax_comp_left,Sat.id_comp]; rfl
  rcases k.eq_or_lt with rfl|b
  · rw [glide_self,Sat.relax_comp_right,Sat.comp_id]; rfl
  rw [glide_lt (t := a),glide_lt (t := b),glide_lt (t := a.trans b),Sat.relax_comp]
  rw [Sat.relax_relax]
  ext : 1
  rw [Sat.relax_app,Sat.relax_app]
  exact D.tri (.horn (l.guard hx hy hz a b)) (l.bend hx hy hz)
      (l.run hx hy a) (l.run hy hz b) (l.run hx hz (a.trans b)) (p a) (q b) (r (a.trans b)) _ _ _ _

lemma descend_glide (s : T.scene.Covers G F) :
    (D.glide l hx hy h p).descend (D.restr _ s) (D.restr _ s) =
      D.glide l hx hy h (fun a => s.trans (p a)) := by
  rcases h.eq_or_lt with rfl|t
  · rw [glide_self,glide_self,Sat.descend_relax,Sat.descend_id]
  · rw [glide_lt (t := t),glide_lt (t := t),Sat.descend_relax,D.descend_playOn _ _ s]

@[reassoc]
lemma glide_res (s : T.scene.Covers G F) (d d' k) :
    (D.glide l hx hy h p).app d d' k ≫ (D.res _ s).app d' =
      (D.res _ s).app d ≫ (D.glide l hx hy h (fun a => s.trans (p a))).app d d' k := by
  rw [← D.descend_glide l hx hy h p s]
  exact (Sat.res_descend ..).symm

end

variable {i j k : Faces K}

abbrev cell (i : Faces K) := D.stave (l.tip i) (rays i)

lemma cell_PM (i : Faces K) : IsPMat (X.W o).rays (D.cell l i) :=
  D.stavePM _ (forest_rays i)

/-- Physical face arrow up to change in bias. -/
def face (h : i ≤ j) :
    Sat (D.cell l i) (D.cell l j) (X.bias (l.tip j) - X.bias (l.tip i)) :=
  (D.glide l (apex_in i) (apex_in j) (apex_mono h) (cover_ray (h (apex_mem i)))).prepend
    (D.res _ (l.guard.rays_mono h))

lemma res_self (σ F) :
    D.res σ (F := F) .refl = 𝟙 _ :=
  QSlot.res_self ..

lemma face_self (i) :
    D.face l (le_refl i) = (Sat.id _).relax (sub_self _).ge := by
  ext : 1
  rw [face,glide_self,res_self,Sat.prepend_app,NatTrans.id_app,Category.id_comp]

variable {H : List (Edge ℝ)}

@[reassoc]
lemma res_trans (σ) (a : T.scene.Covers G F) (b : T.scene.Covers H G) (d) :
    (D.res σ a).app d ≫ (D.res σ b).app d = (D.res σ (b.trans a)).app d := by
  rw [← NatTrans.comp_app]
  exact NatTrans.congr_app (QSlot.res_comp ..) d

lemma face_comp (h : i ≤ j) (g : j ≤ k) :
    (D.face l h).comp (D.face l g) =
      (D.face l (h.trans g)).relax (by apply le_of_eq; abel) := by
  ext : 1
  rwa [face, face, face, Sat.comp_app', Sat.prepend_app, Sat.prepend_app,
    Sat.relax_app, Sat.prepend_app, Category.assoc, D.glide_res_assoc, res_trans_assoc,
    ← Sat.comp_app, D.glide_comp, Sat.relax_app]

lemma face_sub (u : K' ⊆ K) {m n} (h : m ≤ n) :
    D.face (l.sub u) h = D.face l (i := subfan u m) (j := subfan u n) h :=
  rfl

end Perf.Player
namespace Perf

variable (X : Perf C T v u)

lemma pitch_add_bias (σ τ : State T s) (d) :
    X.pitch σ d + (X.bias τ - X.bias σ) = X.pitch τ d := by
  rw [← X.pitch_sub σ τ d, add_sub_cancel]

namespace Player

variable {X} (D : X.Player o)
variable (l : Line T o K) (d : Form)

/-- Physical face diagram at a formal pitch, before integration. -/
@[instance_reducible]
def charts : Faces K ⥤ Chart (X.W o).I ⥤ Obj D.P where
  obj i := (D.cell l i).obj (X.pitch (l.tip i) d)
  map f := (D.face l (leOfHom f)).app _ _ (X.pitch_add_bias ..).le
  map_id i := by rw [face_self,Sat.relax_app,Sat.id_app]; exact (D.cell l i).map_id _
  map_comp {i j k} f g := by
    symm
    rw [← Sat.comp_app,face_comp,Sat.relax_app]
    rw [← add_assoc,X.pitch_add_bias,X.pitch_add_bias]

abbrev faces := D.charts l d ⋙ D.fold

lemma charts_sub (u : K' ⊆ K) :
    D.charts (l.sub u) d = (subfan u).functor ⋙ D.charts l d := rfl

variable {i j : Faces K}

lemma charts_map (f : i ⟶ j) :
    (D.charts l d).map f = (D.face l (leOfHom f)).app _ _ (X.pitch_add_bias ..).le := rfl

lemma faces_map (f : i ⟶ j) :
    (D.faces l d).map f = D.fold.map ((D.charts l d).map f) := rfl

@[reassoc]
lemma charts_inc (f : i ⟶ j) {d d'} (h : d ≤ d') :
    (D.charts l d).map f ≫
        (D.cell l j).map (homOfLE ((X.pitch _).monotone h)) =
      (D.cell l i).map (homOfLE ((X.pitch _).monotone h)) ≫ (D.charts l d').map f := by
  rw [charts_map,charts_map,Sat.post,Sat.pre]

namespace Record

variable {A : Type*} [Category* A] [Abelian A] {D}
variable {O : A ⥤ D.View} [PreservesFiniteColimits O] [O.Faithful]
variable (R : D.Record O)

abbrev line := R.deck.line l

@[reassoc]
lemma view_hop (hx : x ∈ K) (hy : y ∈ K)
    (h : x ≤ y) (p : x < y → T.scene.Covers F [(x,y)]) :
    O.map (((R.line l).hop hx hy h p).app d) ≫ (R.view _ F d).hom =
      (R.view _ F d).hom ≫ D.fold.map ((D.glide l hx hy h p).app _ _ (X.pitch_add_bias ..).le) := by
  rcases h.eq_or_lt with rfl|t
  · rw [PosSys.hop_self,NatTrans.id_app,O.map_id,
      glide_self,Sat.relax_app,Sat.id_app,show homOfLE le_rfl = 𝟙 (X.pitch (l.v hx) d) by exact rfl,
      CategoryTheory.Functor.map_id,D.fold.map_id,
      Category.id_comp,Category.comp_id]
  · rw [(R.line l).hop_lt hx hy p t, D.glide_lt _ _ _ _ t, Sat.relax_app]
    exact R.view_play (l.run hx hy t) (p t) d

@[reassoc]
lemma view_faces (f : i ⟶ j) :
    O.map (((R.line l).faces.map f).app d) ≫ (R.view _ _ d).hom =
      (R.view _ _ d).hom ≫ (D.faces l d).map f := by
  change O.map ((((R.line l).v (apex_in i)).res (l.guard.rays_mono f.le)).app d ≫
    ((R.line l).hop (apex_in i) (apex_in j) (apex_mono f.le)
      (cover_ray (f.le (apex_mem i)))).app d) ≫ (R.view _ _ d).hom =
      (R.view _ _ d).hom ≫ (D.faces l d).map f
  rw [O.map_comp,Category.assoc,R.view_hop]
  rw [faces_map,charts_map,face,Sat.prepend_app,D.fold.map_comp]
  exact R.view_res_assoc _ (l.guard.rays_mono f.le) d _

/-- Identification on integrated faces after recording. -/
def printFaces :
    (R.line l).faces ⋙ ((evaluation _ _).obj d ⋙ O) ≅ D.faces l d :=
  NatIso.ofComponents (fun _ => R.view _ _ d) fun f => R.view_faces l d f

lemma printFaces_app (i) : (R.printFaces l d).app i = R.view (l.tip i) (rays i) d := rfl

end Record
end Player
end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
