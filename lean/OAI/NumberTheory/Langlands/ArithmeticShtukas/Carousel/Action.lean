module

public import OAI.NumberTheory.Langlands.DG.Brand.BrandWhisk
public import OAI.NumberTheory.Langlands.DG.Hub
public import OAI.NumberTheory.Langlands.DG.Cpx

/-!
# Raw coefficient actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

/-- Coefficient (first variable) acts from the second to the third. -/
abbrev Act (R X Y : DGCat.{0}) := Enh R (X ⇉ Y)

/-- Change the argument of an action. -/
def pull {R X Y T : DGCat.{0}} (f : Enh T X) (A : Act R X Y) :
    Act R T Y :=
  (f.pre Y).enh.comp A

/-- Compose at the output of an action. -/
def send {R X Y Z : DGCat.{0}} (f : Enh Y Z) (A : Act R X Y) :
    Act R X Z :=
  (f.post X.bar).comp A

/-- Cellwise evaluation of a raw action. -/
def cells {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]
    {T : DGCat.{0}} (A : Enh (cpx r) T) :
    r ⥤ T.Obj := cpx.ι r ⋙ A.h

instance {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]
    {T : DGCat.{0}} (A : Enh (cpx r) T) : (cells A).Additive := by
  unfold cells
  infer_instance

section
variable {R S X Y Z T V : DGCat.{0}}

lemma send_ob (f : Enh Y Z) (A : Act R X Y) (i) :
    (send f A).ob i = f.comp (A.ob i) := rfl

lemma pull_ob (f : Enh T X) (A : Act R X Y) (i) :
    (pull f A).ob i = (A.ob i).comp f := rfl

open DGCat.Obj

lemma send_send (g : Enh Z T) (f : Enh Y Z) (A : Act R X Y) :
    send g (send f A) = send (g.comp f) A := by
  unfold send
  rw [comp_post,comp_assoc]

lemma pull_pull (f : Enh T X) (g : Enh V T) (A : Act R X Y) :
    pull g (pull f A) = pull (f.comp g) A := by
  unfold pull
  rw [comp_pre, Strict.comp_enh, comp_assoc]

lemma send_pull (g : Enh Y Z) (f : Enh T X) (A : Act R X Y) :
    send g (pull f A) = pull f (send g A) := by
  unfold send pull
  rw [←comp_assoc, pre_then_post, comp_assoc]

lemma send_comp (g : Enh Y Z) (A : Act R X Y) (j : Enh S R) :
    send g (A.comp j) = (send g A).comp j :=
  (comp_assoc ..).symm

lemma pull_comp (f : Enh T X) (A : Act R X Y) (j : Enh S R) :
    pull f (A.comp j) = (pull f A).comp j :=
  (comp_assoc ..).symm

variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]

lemma send_cell (f : Enh Y Z) (A : Act (cpx r) X Y) (i) :
    (cells (send f A)).obj i = f.comp ((cells A).obj i) := rfl

lemma pull_cell (f : Enh T X) (A : Act (cpx r) X Y) (i) :
    (cells (pull f A)).obj i = ((cells A).obj i).comp f := rfl

lemma cells_comp (g : Enh X Y) (A : Enh (cpx r) X) {i j} (u : i ⟶ j) :
    Aligned ((cells (g.comp A)).map u) (g.h.map ((cells A).map u)) := by
  unfold cells
  rw [Functor.comp_map,Functor.comp_map,comp_h_map]
  exact .refl

end

/-! ### Using a multi-pullback -/

/-- Multi-hub with common target, common pin input. -/
abbrev Stage {I : Type} {X O P : DGCat.{0}} (u : I → Enh X P) (d : Enh O P) :=
  Hub u (fun _ => d)

section

variable {I : Type} {X O P T : DGCat.{0}} {u : I → Enh X P} {d : Enh O P}

def bond (H : Stage u d) (i : I) : Brand (Enh H.cat P) :=
  sig (H.link H.cat.bar i H.cat.eta)

lemma bond_fits (H : Stage u d) (i : I) :
    (bond H i).Fits ((u i).comp H.p) (d.comp (H.q i)) := by
  refine (fits _).adjust ?_ ?_ <;> rw [DGCat.Obj.comp_eta]

lemma bond_vertex (H : Stage u d) (i : I) (x) :
    vertex x (bond H i) = sig (H.glue i x) := by
  rw [bond, ←sig_vertex]
  apply aligned
  apply Aligned.of_eq
  exact H.vertex _ _ _ _

lemma sig_link (H : Stage u d) (K : Shape) (i : I) (x : Diag K H.cat) :
    sig (H.link K i x) = pre x (bond H i) := by
  have h : sig (H.link K i (H.cat.eta.comp x)) = pre x (bond H i) := by
    rw [bond, ←sig_pre]
    apply aligned
    exact Hub.pre H i x _
  rwa [DGCat.Obj.eta_comp] at h

end

section

variable {I : Type} {A D : Type} {B C : I → Type}
    [Category.{0} A] [Category.{0} D] [∀ i, Category.{0} (B i)] [∀ i, Category.{0} (C i)]
    {F : ∀ i, A ⥤ C i} {G : ∀ i, B i ⥤ C i}
    {p : D ⥤ A} {q : ∀ i, D ⥤ B i}
    {glue : ∀ i X, (F i).obj (p.obj X) ≅ (G i).obj ((q i).obj X)}

lemma bond_ess (H : IsHub F G p q glue)
    {x : A} {y : ∀ i, B i} {w : ∀ i, Brand (C i)}
    (e : ∀ i, (w i).Fits ((F i).obj x) ((G i).obj (y i))) :
    ∃ (d : D) (a : Brand A) (b : ∀ i, Brand (B i)),
      a.Fits (p.obj d) x ∧ (∀ i, (b i).Fits ((q i).obj d) (y i)) ∧
      ∀ i, map (F i) a * w i = sig (glue i d) * map (G i) (b i) := by
  obtain ⟨d,a,b,h⟩ := H.essSurj x y (fun i => (e i).iso)
  refine ⟨d, sig a, fun i => sig (b i), fits _, fun _ => fits _, fun i => ?_⟩
  rw [←(e i).sig_iso, ←sig_map, ←sig_map, ←square]
  exact h i

lemma bond_full (H : IsHub F G p q glue) {X Y : D}
    {a : Brand A} {b : ∀ i, Brand (B i)}
    (u : a.Fits (p.obj X) (p.obj Y))
    (v : ∀ i, (b i).Fits ((q i).obj X) ((q i).obj Y))
    (sq : ∀ i, map (F i) a * sig (glue i Y) =
      sig (glue i X) * map (G i) (b i)) :
    ∃ c : Brand D, c.Fits X Y ∧ map p c = a ∧ ∀ i, map (q i) c = b i := by
  have h (i) : (F i).map u.iso.hom ≫ (glue i Y).hom =
      (glue i X).hom ≫ (G i).map (v i).iso.hom := by
    have t := sq i
    rw [←u.sig_iso, ←(v i).sig_iso, ←sig_map, ←sig_map, ←square] at t
    exact t
  obtain ⟨f,r,s⟩ := H.full _ _ h
  have : IsIso f := H.iso _ (by rw [r]; infer_instance) (fun i => by rw [s]; infer_instance)
  refine ⟨_, fits (asIso f), ?_, fun i => ?_⟩
  · rw [←sig_map, ←u.sig_iso]
    exact congrArg _ (Iso.ext r)
  · rw [←sig_map, ←(v i).sig_iso]
    exact congrArg _ (Iso.ext (s i))

end

section

variable {I : Type} {X O P : DGCat.{0}} {u : I → Enh X P} {d : Enh O P}
    (H : Stage u d) {K : Shape}

lemma stage_full {x y : Diag K H.cat}
    {a : Brand (Diag K X)} {b : I → Brand (Diag K O)}
    (ha : a.Fits (H.p.comp x) (H.p.comp y))
    (hb : ∀ i, (b i).Fits ((H.q i).comp x) ((H.q i).comp y))
    (sq : ∀ i, post (u i) a * pre y (bond H i) =
      pre x (bond H i) * post d (b i)) :
    ∃ c : Brand (Diag K H.cat), c.Fits x y ∧ post H.p c = a ∧ ∀ i, post (H.q i) c = b i :=
  bond_full (H.post K) ha hb (fun i => by rw [sig_link, sig_link]; exact sq i)

lemma stage_ess {x : Diag K X} {y : I → Diag K O} {w : I → Brand (Diag K P)}
    (e : ∀ i, (w i).Fits ((u i).comp x) (d.comp (y i))) :
    ∃ (z : Diag K H.cat) (a : Brand (Diag K X)) (b : I → Brand (Diag K O)),
      a.Fits (H.p.comp z) x ∧ (∀ i, (b i).Fits ((H.q i).comp z) (y i)) ∧
      ∀ i, post (u i) a * w i = pre z (bond H i) * post d (b i) := by
  obtain ⟨z,a,b,ha,hb,sq⟩ := bond_ess (H.post K) (x := x) (y := y) e
  exact ⟨z,a,b,ha,hb,fun i => by rw [←sig_link]; exact sq i⟩

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
