module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Family

/-! # The universal quotient property -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory
namespace BSD.P6.PathMark

universe v u v' u'

namespace VB
variable {X Y Z T : QP ℚ} {A B D E F G : VB X}

/-- The two quotients correspond under a map. -/
def Carries (q : A ⟶ E) (a : A ⟶ B) (r : B ⟶ F) : Prop :=
  ∃ e : E ≅ F, q ≫ e.hom = a ≫ r

theorem Carries.refl (q : A ⟶ E) : Carries q (𝟙 _) q :=
  ⟨.refl _,rfl⟩

namespace Carries
variable {q : A ⟶ E} {r : B ⟶ F} {s : D ⟶ G} {a : A ⟶ B} {b : B ⟶ D}

theorem trans (h : Carries q a r) (k : Carries r b s) : Carries q (a ≫ b) s := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨e ≪≫ f, by rw [Iso.trans_hom, ← Category.assoc, he, Category.assoc, hf]; rfl⟩

theorem symm (h : Carries q a r) {c : B ⟶ A} (w : c ≫ a = 𝟙 _) : Carries r c q := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm, by rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, he,
    ← Category.assoc, w, Category.id_comp]⟩

theorem cancel (h : Carries q a r) [IsIso a] (k : Carries q (a ≫ b) s) :
    Carries r b s := by
  simpa using (h.symm (IsIso.inv_hom_id a)).trans k

theorem pull (h : Carries q a r) (u : Y ⟶ X) : Carries (q.pull u) (a.pull u) (r.pull u) := by
  obtain ⟨e,he⟩ := h
  exact ⟨pullIso e u, congrArg (Hom.pull · u) he⟩

def iso (h : Carries q a r) : E ≅ F := h.choose

@[reassoc] theorem iso_comm (h : Carries q a r) :
    q ≫ h.iso.hom = a ≫ r := h.choose_spec

end Carries

/-- The map v to a candidate projectivization exhibits our quotient. -/
def Shows (E : VB X) (π : Y ⟶ X) {H : VB Y} (p : E.pull π ⟶ H)
    (u : T ⟶ X) {L : VB T} (q : E.pull u ⟶ L) (v : T ⟶ Y) : Prop :=
  ∃ w : u = v ≫ π, Carries q (E.move w) (p.pull v)

/-- Projective-bundle universal property, tested on smooth QPs. -/
structure Classifies (E : VB X) (π : Y ⟶ X) {H : VB Y} (p : E.pull π ⟶ H) : Prop where
  line : H.Rank 1
  surj : Surj p
  lift {T : QP ℚ} {L : VB T} (u : T ⟶ X) (q : E.pull u ⟶ L)
      (l : L.Rank 1) (s : Surj q) :
    ∃ v, Shows E π p u q v
  ext {T : QP ℚ} {v v' : T ⟶ Y} (w : v ≫ π = v' ≫ π) :
    Carries (p.pull v) (E.move w) (p.pull v') → v = v'

variable {π : Y ⟶ X} {H : VB Y} {p : E.pull π ⟶ H}

namespace Shows
variable {u : T ⟶ X} {L : VB T} {q : E.pull u ⟶ L} {v : T ⟶ Y}

theorem base (h : Shows E π p u q v) : v ≫ π = u := h.choose.symm

theorem carries (h : Shows E π p u q v) :
    Carries q (E.move h.base.symm) (p.pull v) := h.choose_spec

theorem pull (h : Shows E π p u q v) (a : Z ⟶ T) :
    Shows E π p (a ≫ u) (q.pull a) (a ≫ v) := by
  obtain ⟨rfl,h⟩ := h
  exact ⟨rfl,h.pull a⟩

theorem unique (h : Shows E π p u q v) (P : Classifies E π p)
    {v'} (k : Shows E π p u q v') : v = v' := by
  obtain ⟨rfl,h⟩ := h
  obtain ⟨w,k⟩ := k
  exact P.ext w (h.cancel k)

def iso (h : Shows E π p u q v) : L ≅ H.pull v := h.carries.iso

theorem iso_comm (h : Shows E π p u q v) :
    q ≫ h.iso.hom = E.move h.base.symm ≫ p.pull v := h.carries.iso_comm

end Shows

/-- Like `Shows` with an extra identification of the bundle. -/
def Via (E : VB X) (π : Y ⟶ X) {H : VB Y} (p : E.pull π ⟶ H)
    {D L : VB T} (q : D ⟶ L) (u : T ⟶ X) (a : D ⟶ E.pull u) (v : T ⟶ Y) : Prop :=
  ∃ w : u = v ≫ π, Carries q (a ≫ E.move w) (p.pull v)

theorem Classifies.via (P : Classifies E π p)
    {D L : VB T} {q : D ⟶ L} (l : L.Rank 1) (s : Surj q)
    (u : T ⟶ X) (a : D ⟶ E.pull u) [IsIso a] :
    ∃ v, Via E π p q u a v := by
  obtain ⟨v,w,h⟩ := P.lift u (inv a ≫ q) l ((VB.surj _).comp s)
  have b : Carries q a (inv a ≫ q) := ⟨.refl _,by simp⟩
  exact ⟨v,w,b.trans h⟩

namespace Via

variable {D L : VB T} {q : D ⟶ L} {u : T ⟶ X} {a : D ⟶ E.pull u} {v : T ⟶ Y}

theorem pull (h : Via E π p q u a v) (s : Z ⟶ T) :
    Via E π p (q.pull s) (s ≫ u) (a.pull s) (s ≫ v) := by
  obtain ⟨rfl,h⟩ := h
  exact ⟨rfl,h.pull s⟩

theorem unique (h : Via E π p q u a v) [IsIso a] (P : Classifies E π p)
    {v'} (k : Via E π p q u a v') : v = v' := by
  obtain ⟨rfl,h⟩ := h
  obtain ⟨w,k⟩ := k
  exact P.ext w (Carries.cancel (a := a) h k)

end Via

theorem carries_move (p : E.pull π ⟶ H) {v v' : T ⟶ Y} (w : v = v') :
    Carries (p.pull v) (E.move (congrArg (· ≫ π) w)) (p.pull v') := by
  cases w; exact Carries.refl _

/-! ### Base change -/

theorem pb_of_pullback {π : T ⟶ X} {r : T ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (sm : QP.FiberSmooth u v) (h : IsPullback π r u v) :
    QP.PB π r u v := by
  have P := QP.fiberSquare sm
  let e := P.isPullback.isoIsPullback X Y h
  exact Sch.PtPullback.of (P.pb.of_iso ((QP.toSch ℚ).mapIso e) (.refl _) (.refl _) (.refl _)
    (congrArg QP.Hom.hom (P.isPullback.isoIsPullback_hom_fst X Y h).symm)
    (congrArg QP.Hom.hom (P.isPullback.isoIsPullback_hom_snd X Y h).symm)
    rfl rfl)

variable {W : QP ℚ} {F : VB Z} {ρ : W ⟶ Z} {L : VB W} {q : F.pull ρ ⟶ L}
  {u : X ⟶ Z}

theorem Hom.move_post (a : E ⟶ F.pull u) {s t : T ⟶ X} (h : s = t) :
    E.move h ≫ a.pull t = a.pull s ≫ F.move (congrArg (· ≫ u) h) := by
  cases h; rfl

theorem Carries.pre {A B D M : VB X} (a : A ⟶ B) (q : B ⟶ D) (p : A ⟶ M) :
    Carries (a ≫ q) (𝟙 _) p ↔ Carries p a q :=
  (show Carries (a ≫ q) (𝟙 _) p ↔ Carries p (𝟙 _) (a ≫ q) from
    ⟨fun h => h.symm rfl, fun h => h.symm rfl⟩)

theorem Via.classifies_iff (Q : Classifies F ρ q)
    (a : E ⟶ F.pull u) [IsIso a] {v : Y ⟶ W}
    (k : Via F ρ q p (π ≫ u) (a.pull π) v)
    (s : T ⟶ X) (t : T ⟶ W) (w : s ≫ u = t ≫ ρ) (l : T ⟶ Y) :
    Shows E π p s (a.pull s ≫ F.move w ≫ q.pull t) l ↔ l ≫ π = s ∧ l ≫ v = t := by
  constructor
  · rintro ⟨rfl,h⟩
    refine ⟨rfl,?_⟩
    have h' : Via F ρ q (p.pull l) ((l ≫ π) ≫ u) (a.pull (l ≫ π)) t :=
      ⟨w,(Carries.pre _ _ _).mp h⟩
    exact h'.unique Q (k.pull l) |>.symm
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,(Carries.pre _ _ _).mpr (k.pull l).choose_spec⟩

theorem Classifies.cartesian (P : Classifies E π p) (Q : Classifies F ρ q)
    (a : E ⟶ F.pull u) [IsIso a] {v : Y ⟶ W}
    (k : Via F ρ q p (π ≫ u) (a.pull π) v) :
    IsPullback π v u ρ := by
  refine .mk' k.choose ?_ ?_
  · intro T l m h g
    have z := k.classifies_iff Q a (m ≫ π) (m ≫ v) (k.pull m).choose
    exact ((z l).mpr ⟨h,g⟩).unique P ((z m).mpr ⟨rfl,rfl⟩)
  · intro T s t w
    obtain ⟨l,h⟩ := P.lift s (a.pull s ≫ F.move w ≫ q.pull t) (Q.line.pull t)
      ((VB.surj _).comp ((VB.surj _).comp (Q.surj.pull t)))
    exact ⟨l,(k.classifies_iff Q a s t w l).mp h⟩

theorem Classifies.pb (P : Classifies E π p) (Q : Classifies F ρ q)
    (a : E ⟶ F.pull u) [IsIso a] {v : Y ⟶ W}
    (k : Via F ρ q p (π ≫ u) (a.pull π) v)
    (sm : AlgebraicGeometry.Smooth ρ.hom.scheme.left) :
    QP.PB π v u ρ :=
  pb_of_pullback (QP.fiberSmooth' _ _ sm) (P.cartesian Q a k)

theorem Via.ofShows {v : Y ⟶ W}
    {a : E ⟶ F.pull u}
    (k : Via F ρ q p (π ≫ u) (a.pull π) v)
    {s : T ⟶ X} {l : T ⟶ Y} {M : VB T} {r : E.pull s ⟶ M}
    (h : Shows E π p s r l) :
    Via F ρ q r (s ≫ u) (a.pull s) (l ≫ v) := by
  obtain ⟨rfl,e⟩ := h
  exact ⟨(k.pull l).choose, e.trans (k.pull l).choose_spec⟩

theorem Carries.cancel_right {A B C D E F : VB T} {q : A ⟶ D} {r : B ⟶ E} {s : C ⟶ F}
    {a : A ⟶ B} {b : B ⟶ C} (h : Carries q (a ≫ b) s) (k : Carries r b s) :
    Carries q a r := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,k⟩ := k
  exact ⟨e ≪≫ f.symm, by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h, Category.assoc a b, ← k]; simp⟩

theorem Via.shows_iff {v : Y ⟶ W} {a : E ⟶ F.pull u}
    (k : Via F ρ q p (π ≫ u) (a.pull π) v)
    (s : T ⟶ X) (l : T ⟶ Y) {M : VB T} (r : E.pull s ⟶ M) :
    Shows E π p s r l ↔
      l ≫ π = s ∧ Via F ρ q r (s ≫ u) (a.pull s) (l ≫ v) := by
  refine ⟨fun h => ⟨h.base,k.ofShows h⟩,?_⟩
  rintro ⟨rfl,_,h⟩
  exact ⟨rfl,Carries.cancel_right h (k.pull l).choose_spec⟩

theorem Classifies.changeBase (Q : Classifies F ρ q)
    (a : E ⟶ F.pull u) [IsIso a] {v : Y ⟶ W}
    (k : Via F ρ q p (π ≫ u) (a.pull π) v)
    (sq : IsPullback π v u ρ) :
    Classifies E π p := by
  constructor
  · exact (Q.line.pull v).iso k.choose_spec.iso.symm
  · obtain ⟨w,e,h⟩ := k
    rw [e.eq_comp_inv.mpr h]
    exact (((VB.surj _).comp (VB.surj _)).comp (Q.surj.pull _)).comp (VB.surj _)
  · intro T M s r l h
    obtain ⟨t,g⟩ := Q.via l h (s ≫ u) (a.pull s)
    obtain ⟨b,bs,rfl⟩ := sq.exists_lift _ _ g.choose
    exact ⟨b,(k.shows_iff _ _ _).mpr ⟨bs,g⟩⟩
  · intro T b c w h
    refine sq.hom_ext w ?_
    have s : Shows E π p (b ≫ π) (p.pull b) c := ⟨w,h⟩
    exact ((k.ofShows s).unique Q (k.pull b)).symm

theorem Classifies.shows_iso {Y' : QP ℚ} {π' : Y' ⟶ X} {H' : VB Y'} {p' : E.pull π' ⟶ H'}
    (P : Classifies E π p) (P' : Classifies E π' p')
    {f : Y' ⟶ Y} (hf : Shows E π p π' p' f) : IsIso f :=
  (Classifies.cartesian (u := 𝟙 X) P' P (𝟙 E) hf).isIso_snd_of_isIso

/-- A projective-bundle model for E. -/
structure Proj (E : VB X) where
  space : QP ℚ
  π : space ⟶ X
  hyper : VB space
  quotient : E.pull π ⟶ hyper
  universal : Classifies E π quotient

namespace Proj

variable (P : Proj E) (Q : Proj F)

theorem line : P.hyper.Rank 1 := P.universal.line

theorem surj : Surj P.quotient := P.universal.surj

def map (u : X ⟶ Z) (a : E ⟶ F.pull u) [IsIso a] : P.space ⟶ Q.space :=
  (Q.universal.via P.line P.surj (P.π ≫ u) (a.pull P.π)).choose

theorem via_map (u : X ⟶ Z) (a : E ⟶ F.pull u) [IsIso a] :
    Via F Q.π Q.quotient P.quotient (P.π ≫ u) (a.pull P.π) (P.map Q u a) :=
  (Q.universal.via P.line P.surj (P.π ≫ u) (a.pull P.π)).choose_spec

theorem map_π (u : X ⟶ Z) (a : E ⟶ F.pull u) [IsIso a] :
    P.map Q u a ≫ Q.π = P.π ≫ u :=
  (P.via_map Q u a).choose.symm

theorem map_eq (u : X ⟶ Z) (a : E ⟶ F.pull u) [IsIso a]
    (s : T ⟶ P.space) (t : T ⟶ Q.space) :
    s ≫ P.map Q u a = t ↔ Via F Q.π Q.quotient (P.quotient.pull s)
      ((s ≫ P.π) ≫ u) (a.pull (s ≫ P.π)) t := by
  constructor
  · rintro rfl; exact (P.via_map Q u a).pull s
  · intro h; exact (h.unique Q.universal ((P.via_map Q u a).pull s)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Proj
