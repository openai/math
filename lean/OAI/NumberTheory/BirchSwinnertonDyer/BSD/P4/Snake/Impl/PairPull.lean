module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Coinc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl.Shape

/-!
# Shape invariance under exact pulling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject
open Category Preadditive

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

open QSlot

variable {D V : Type*} [Category* D] [Abelian D] [Category* V] [Abelian V]
  {P : Pull T C V} {Q : Pull T D V}

section
variable {E H X : T ⥤ C} {d : Cut T}

def p_pull {s : E ⟶ H} {t : E ⟶ X} (A : PShape d s t) (p : P.Fixes d) :
    PShape d (P.u.map s) (P.u.map t) :=
  ⟨_, ses_pre (A.ses.map P.u) (p.dip _), by rw [assoc, ← P.u.map_comp, A.comm, p.dip_in]⟩

def n_pull {s : H ⟶ E} {t : X ⟶ E} (A : NShape d s t) (p : P.Fixes d) :
    NShape d (P.u.map s) (P.u.map t) :=
  ⟨_, ses_post (A.ses.map P.u) (p.rise _), by rw [← P.u.map_comp_assoc, A.comm, p.out_rise]⟩

end

variable {F : List (Edge ι)} {E H X : Bundle S C} {H' X' : Bundle S D}

def send (p : P.Slot S F) (f : On F H X) :
    QSlot (P.u.obj H.obj) (S.cuts F) ⟶ QSlot (P.u.obj X.obj) (S.cuts F) :=
  (p.iso H).inv ≫ P.u.map (f.ar _ .refl) ≫ (p.iso X).hom

lemma send_comp (p : P.Slot S F) (f : On F E H) (g : On F H X) :
    send p (f.comp g) = send p f ≫ send p g := by
  simp [send]

lemma send_global (p : P.Slot S F) (f : On [] H X) :
    send p (f.more .nil) = map (S.cuts F) (P.u.map f.hom) := by
  rw [← cancel_epi (π _ (S.cuts F)), π_map, send, On.more_ar, p.π_iso_inv_assoc,
    ← P.u.map_comp_assoc, On.π_ar, P.u.map_comp, assoc, p.π_iso_hom]

/-- A square between pulled arms. -/
def Sq (p : P.Slot S F) (q : Q.Slot S F) (s : Coinc P Q H H') (t : Coinc P Q X X')
    (f : On F H X) (g : On F H' X') : Prop :=
  P.u.map (f.ar _ .refl) ≫ (t.slot p q).hom =
    (s.slot p q).hom ≫ Q.u.map (g.ar _ .refl)

section

variable {p : P.Slot S F} {q : Q.Slot S F} {s : Coinc P Q H H'} {t : Coinc P Q X X'}
  {f : On F H X} {g : On F H' X'}

lemma Sq.symm (e : Sq p q s t f g) : Sq q p s.symm t.symm g f := by
  rw [Sq, Coinc.symm_slot, Coinc.symm_slot, Iso.symm_hom, Iso.symm_hom,
    ← cancel_epi (s.slot p q).hom, Iso.hom_inv_id_assoc, ← assoc, ← e,
    assoc, Iso.hom_inv_id, comp_id]

@[reassoc]
lemma Sq.comm (e : Sq p q s t f g) :
    send p f ≫ map (S.cuts F) t.hom = map (S.cuts F) s.hom ≫ send q g := by
  unfold Sq Coinc.slot at e
  rw [← cancel_epi (p.iso H).hom, ← cancel_mono (q.iso X').inv]
  simpa [send] using e

end

variable [LinearOrder ι] {K : Finset ι} {i j : ι} {Y : T ⥤ V}

lemma pull_arms (p : P.Pins S K j) (X : Bundle S C) :
    Regular (P.u.obj X.obj) (S.cuts (arms K j)) :=
  p.star.frozen.regular (X.regular (forest_arms ..))

section Positive

variable {r : PReq K j H X} {r' : PReq K j H' X'}
  (A : PPair r) (B : PPair r') (p : P.Pins S K j) (q : Q.Pins S K j)

lemma pos_pair_pull_ext (p : P.Pins S K j) (out : Outside K F)
    {f g : Y ⟶ P.u.obj (A.bundle.slot F)} :
    f ≫ P.u.map (A.short.ar F .nil) = g ≫ P.u.map (A.short.ar F .nil) →
    f ≫ P.u.map (A.top.ar F .nil) = g ≫ P.u.map (A.top.ar F .nil) → f = g :=
  p_ext (p_pull (p_slot A out) p.div)
    (p.div.reg (regular_sum (X.slot_regular (out.arms_append j))))

@[reassoc]
lemma p_leg (hi : i ∈ K) :
    map (S.cuts [(i,j)]) (P.u.map A.short.hom) ≫ send (p.slot hi) (r.arm hi) =
      map (S.cuts [(i,j)]) (P.u.map A.top.hom) := by
  rw [← send_global (p.slot hi), ← send_comp, ← send_global (p.slot hi)]
  congr 1
  exact On.ext (A.leg ..)

variable (s : Coinc P Q H H') (t : Coinc P Q X X')
  (sq : ∀ ⦃i⦄ (hi : i ∈ K), Sq (p.slot hi) (q.slot hi) s t (r.arm hi) (r'.arm hi))
include sq

lemma p_hom :
    ∃ f, f ≫ Q.u.map B.short.hom = P.u.map A.short.hom ≫ s.hom ∧
      f ≫ Q.u.map B.top.hom = P.u.map A.top.hom ≫ t.hom := by
  apply p_lift (p_pull B.shape q.div) (pull_arms q X')
  refine armwise (fun i hi => ⟨_, p_leg B q hi, ?_⟩)
  change map (S.cuts [(i,j)]) _ ≫ _ = map (S.cuts [(i,j)]) _
  rw [QSlot.map_comp, QSlot.map_comp, assoc, ← (sq hi).comm, p_leg_assoc A p]

lemma pos_pair_pull_exists :
    ∃ e : Coinc P Q A.bundle B.bundle,
      P.u.map A.short.hom ≫ s.hom = e.hom ≫ Q.u.map B.short.hom ∧
      P.u.map A.top.hom ≫ t.hom = e.hom ≫ Q.u.map B.top.hom := by
  obtain ⟨f,fs,ft⟩ := p_hom A B p q s t sq
  obtain ⟨g,gs,gt⟩ := p_hom B A q p s.symm t.symm (fun _ hi => (sq hi).symm)
  refine ⟨⟨f,g,?_,?_⟩, fs.symm, ft.symm⟩
  · apply p_ext (p_pull A.shape p.div) (regular_sum (pull_arms p X))
    · rw [assoc, gs, ← assoc, fs]; simp
    · rw [assoc, gt, ← assoc, ft]; simp
  · apply p_ext (p_pull B.shape q.div) (regular_sum (pull_arms q X'))
    · rw [assoc, fs, ← assoc, gs]; simp
    · rw [assoc, ft, ← assoc, gt]; simp

end Positive

section Negative

variable {r : NReq K j H X} {r' : NReq K j H' X'}
  (A : NPair r) (B : NPair r') (p : P.Pins S K j) (q : Q.Pins S K j)

lemma neg_pair_pull_ext (p : P.Pins S K j) (out : Outside K F)
    (reg : ∀ ⦃i⦄, i ∈ K → Reg Y (S.cut (i,j)))
    {f g : P.u.obj (A.bundle.slot F) ⟶ Y} :
    P.u.map (A.short.ar F .nil) ≫ f = P.u.map (A.short.ar F .nil) ≫ g →
    P.u.map (A.top.ar F .nil) ≫ f = P.u.map (A.top.ar F .nil) ≫ g → f = g :=
  n_ext (n_pull (n_slot A out) p.div) (reg_sum (armwise reg))

lemma n_leg (hi : i ∈ K) :
    send (p.slot hi) (r.arm hi) ≫ map (S.cuts [(i,j)]) (P.u.map A.short.hom) =
      map (S.cuts [(i,j)]) (P.u.map A.top.hom) := by
  rw [← send_global (p.slot hi), ← send_comp, ← send_global (p.slot hi)]
  congr 1
  exact On.ext (A.leg ..)

variable (s : Coinc P Q H H') (t : Coinc P Q X X')
  (sq : ∀ ⦃i⦄ (hi : i ∈ K), Sq (p.slot hi) (q.slot hi) t s (r.arm hi) (r'.arm hi))
include sq

lemma n_hom :
    ∃ f, P.u.map A.short.hom ≫ f = s.hom ≫ Q.u.map B.short.hom ∧
      P.u.map A.top.hom ≫ f = t.hom ≫ Q.u.map B.top.hom := by
  apply n_desc (n_pull A.shape p.div) (pull_arms p X) (pull_arms q _)
  refine armwise (fun i hi => ⟨_, n_leg A p hi, ?_⟩)
  change _ ≫ map (S.cuts [(i,j)]) _ = map (S.cuts [(i,j)]) _
  rw [QSlot.map_comp, QSlot.map_comp, (sq hi).comm_assoc, n_leg B q]

lemma neg_pair_pull_exists :
    ∃ e : Coinc P Q A.bundle B.bundle,
      P.u.map A.short.hom ≫ e.hom = s.hom ≫ Q.u.map B.short.hom ∧
      P.u.map A.top.hom ≫ e.hom = t.hom ≫ Q.u.map B.top.hom := by
  obtain ⟨f,fs,ft⟩ := n_hom A B p q s t sq
  obtain ⟨g,gs,gt⟩ := n_hom B A q p s.symm t.symm (fun _ hi => (sq hi).symm)
  refine ⟨⟨f,g,?_,?_⟩, fs, ft⟩
  · apply n_ext (n_pull A.shape p.div) (regular_sum (pull_arms p _))
    · rw [← assoc, fs, assoc, gs]; simp
    · rw [← assoc, ft, assoc, gt]; simp
  · apply n_ext (n_pull B.shape q.div) (regular_sum (pull_arms q _))
    · rw [← assoc, gs, assoc, fs]; simp
    · rw [← assoc, gt, assoc, ft]; simp

end Negative

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl
