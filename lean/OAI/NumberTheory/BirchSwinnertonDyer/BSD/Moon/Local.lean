module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Locus

/-!
# Generation by sections on étale tests, and the AC case
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

variable {X Y : Land}

namespace Loc

variable {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop}

theorem cover (h : Loc X P) :
    ∀ x, ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ P f ∧ x ∈ Set.range f :=
  h.here _ (fun _ f e p y ↦ ⟨_, f, e, p, y, rfl⟩)

theorem of_cover
    (res : ∀ ⦃Y⦄ (f : Y ⟶ X), P f → ∀ ⦃Z⦄ (g : Z ⟶ Y), P (g ≫ f))
    (h : ∀ x, ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ P f ∧ x ∈ Set.range f) :
    Loc X P := by
  constructor
  intro Y f R k y
  obtain ⟨Z, d, e, p, z, hz⟩ := h (f y)
  obtain ⟨W, a, b, w, eb, sq, _, rfl⟩ := e.common f hz
  exact k b eb (sq ▸ res d p a) w

theorem of_here
    (res : ∀ ⦃Y⦄ (f : Y ⟶ X), P f → ∀ ⦃Z⦄ (g : Z ⟶ Y), P (g ≫ f))
    (h : ∀ R : X.Pt → Prop, (∀ ⦃Y⦄ (f : Y ⟶ X), Et f → P f → ∀ y, R (f y)) →
      ∀ x, R x) :
    Loc X P :=
  of_cover res (h _ fun _ f e p y ↦ ⟨_, f, e, p, y, rfl⟩)

end Loc

namespace Box

variable {A B : Box X} {f : Y ⟶ X} {s : ∀ y, A.stalk (f y)}

theorem gl_of_cover (h : ∀ y, ∃ (Z : Land) (g : Z ⟶ Y), Et g ∧
    A.Gl (g ≫ f) (fun z ↦ s (g z)) ∧ y ∈ Set.range g) :
    A.Gl f s :=
  A.descent f (Loc.of_cover (fun _ _ hg _ d ↦ hg.res d) h)

theorem gl_of_here
    (h : ∀ R : Y.Pt → Prop, (∀ ⦃Z⦄ (g : Z ⟶ Y), Et g →
      A.Gl (g ≫ f) (fun z ↦ s (g z)) → ∀ z, R (g z)) →
      ∀ y, R y) :
    A.Gl f s :=
  A.descent f (Loc.of_here (fun _ _ hg _ d ↦ hg.res d) h)

/-- If each germ can be realized on an étale test by a section satisfying
a restriction-stable predicate, then each section on any test locally
satisfies it. -/
theorem Gl.loc (hs : A.Gl f s)
    (P : ∀ ⦃Z⦄ (d : Z ⟶ X), (∀ z, A.stalk (d z)) → Prop)
    (res : ∀ ⦃Z⦄ (d : Z ⟶ X) (t), P d t → ∀ ⦃W⦄ (a : W ⟶ Z),
      P (a ≫ d) (fun w ↦ t (a w)))
    (real : ∀ Q : (∀ x, A.stalk x → Prop),
      (∀ ⦃Z⦄ (d : Z ⟶ X), Et d → ∀ t, A.Gl d t → P d t → ∀ z, Q (d z) (t z)) →
      ∀ x m, Q x m) :
    Loc Y (fun _ g ↦ P (g ≫ f) (fun z ↦ s (g z))) := by
  have cg {Z} {d c : Z ⟶ X} (e : d = c) {t} (p : P d t) :
      P c (fun z ↦ A.castStalk (atPt e z) (t z)) := by cases e; exact p
  refine Loc.of_here (fun _ _ p ↦ res _ _ p) ?_
  intro R k y
  refine real (fun x m ↦ ∀ y (h : x = f y), A.castStalk h m = s y → R y)
    ?_ (f y) (s y) y rfl rfl
  intro Z d ed t ht p z y' h e
  obtain ⟨W, a, b, w, eb, sq, rfl, rfl⟩ := ed.common f h
  refine ((ht.res a).rebase sq).sep_eq (hs.res b) (fun w ↦ R (b w)) ?_ w e
  intro V g eg ez
  apply k (g ≫ b) (eg.comp eb)
  have hp := res _ _ (cg sq (res d _ p a)) g
  rw [funext ez] at hp
  exact hp

theorem Gl.loc_et (hs : A.Gl f s) :
    Loc Y (fun Z g ↦
      ∃ (W : Land) (d : W ⟶ X) (t : _) (a : Z ⟶ W) (e : a ≫ d = g ≫ f),
        Et d ∧ A.Gl d t ∧ ∀ z, A.castStalk (atPt e z) (t (a z)) = s (g z)) := by
  refine hs.loc
    (fun Z b u ↦ ∃ (W : Land) (d : W ⟶ X) (t : _) (a : Z ⟶ W) (e : a ≫ d = b),
      Et d ∧ A.Gl d t ∧ ∀ z, A.castStalk (atPt e z) (t (a z)) = u z) ?_ ?_
  · rintro _ _ _ ⟨W,d,t,a,rfl,ed,ht,h⟩ _ g
    exact ⟨W,d,t,g ≫ a,rfl,ed,ht,fun z ↦ h (g z)⟩
  · exact fun Q k ↦ A.germ_ind Q (fun _ d ed t ht ↦
      k d ed t ht ⟨_, d, t, 𝟙 _, rfl, ed, ht, fun _ ↦ rfl⟩)

theorem Passes.of_et {m : ∀ x, A.stalk x → B.stalk x}
    (h : ∀ ⦃Z⦄ (d : Z ⟶ X), Et d → ∀ t, A.Gl d t →
      B.Gl d (fun z ↦ m (d z) (t z))) :
    Passes A B m :=
  fun _ _ _ hs ↦ B.descent _ <| hs.loc
    (fun _ d t ↦ B.Gl d (fun z ↦ m (d z) (t z)))
    (fun _ _ _ p _ a ↦ p.res a)
    (fun Q k ↦ A.germ_ind Q (fun _ d ed t ht ↦ k d ed t ht (h d ed t ht)))

end Box
end BSD.Moon

/-! ## Algebraically closed fields -/

namespace BSD.Moon

open Plate

variable {K : Type} [Field K] [IsAlgClosed K] [Countable K]

section

open AlgebraicGeometry Land

omit [IsAlgClosed K] in
private theorem sole : Subsingleton (spec K).scm :=
  inferInstanceAs (Subsingleton (Spec (.of K)))

-- Section construction as in Ft.exists_over_center.
theorem Et.ac_section {Y : Land} {f : Y ⟶ spec K} (h : Et f) (y : Y.Pt) :
    ∃ s : spec K ⟶ Y, s ≫ f = 𝟙 _ ∧ s (f y) = y := by
  obtain ⟨t, yt, c⟩ := isClosed_closure.exists_closed_singleton
    (Set.singleton_nonempty y.top).closure
  let s : spec K ⟶ Y := arrow (pointOfClosedPoint f.scm t c)
  have e : s ≫ f = 𝟙 _ := by
    refine arrow_ext ?_
    rw [comp_scm, id_scm, show s.scm = _ from arrow_scm _]
    exact pointOfClosedPoint_comp ..
  have hs : Et s := Et.of_comp (by rw [e]; exact .id _) h
  have m : t ∈ Set.range s.scm :=
    ⟨(f y).top, by
      rw [show s.scm = _ from arrow_scm _]
      exact pointOfClosedPoint_apply ..⟩
  have l : y ∈ Set.range s := (hs.ft.mem_range y).mpr
    ((specializes_iff_mem_closure.mpr yt).mem_open s.scm.isOpenMap.isOpen_range m)
  obtain ⟨x, hx⟩ := l
  refine ⟨s, e, ?_⟩
  rw [← hx, ← comp_apply s f, e, id_apply]

end

namespace Box

theorem ac_eval (A : Box (spec K)) (x : (spec K).Pt) :
    Function.Bijective (A.eval x) := by
  constructor
  · exact fun s t e ↦ sec.ext fun y ↦ (s.gl.eq_of_top t.gl (sole.elim y.top x.top)).mpr e
  · refine A.germ_ind (fun x a ↦ ∃ s : A.sec, s x = a) ?_ x
    intro Y f hf t ht y
    obtain ⟨r, e, g⟩ := hf.ac_section y
    exact ⟨⟨_, (ht.res r).rebase e⟩, alongDG_dep (fun y ↦ A.stalk (f y)) t g⟩

/-- The canonical map from constant global sections. -/
def fromSec {X : Land} (A : Box X) :
    (const X A.sec A.sec_bdd).raw A :=
  const.lift _ (DG.iHom.id A.sec)

@[simp] theorem fromSec_apply {X : Land} (A : Box X) (x) (s : A.sec) :
    fromSec A x s = s x := rfl

theorem closed_fromSec {X : Land} (A : Box X) :
    (fromSec A).Closed 0 :=
  ⟨(const.lift _).deg₀ (DG.iHom.deg_id _),
   (const.lift _).cycle (DG.iHom.cycle_id _)⟩

theorem ac_fromSec (A : Box (spec K)) : (fromSec A).Bij :=
  A.ac_eval

theorem ac_germ (A B : Box (spec K)) (x : (spec K).Pt) :
    Function.Bijective (germ (A := A) (B := B) x) := by
  constructor
  · intro u v e
    refine raw.ext' fun y a ↦ ?_
    obtain ⟨s, rfl⟩ := (A.ac_eval y).2 a
    have t : rs u s = rs v s := (B.ac_eval x).1 (DFunLike.congr_fun e (s x))
    exact DFunLike.congr_fun t y
  · intro u
    obtain ⟨v, p, -⟩ := A.ac_fromSec.exists_inv A.closed_fromSec.deg
    obtain ⟨w, q, -⟩ := B.ac_fromSec.exists_inv B.closed_fromSec.deg
    let m := DG.iHom.comp (w x) (DG.iHom.comp u (fromSec A x))
    refine ⟨(const.lift _ m).comp v, DFunLike.ext _ _ fun a ↦ ?_⟩
    change ((fromSec B).comp w) x (u (((fromSec A).comp v) x a)) = u a
    rw [q, p]
    rfl

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
