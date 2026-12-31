module

public import OAI.NumberTheory.Langlands.BUP.UltraDef
public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag
public import OAI.NumberTheory.Langlands.DG.StableDiag

/-! # Arrows on bounded ultraproducts -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory Limits Filter DG

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {C : I → DGCat.{0}} {D : J → DGCat.{0}}
variable [∀ i, Stable (C i)] [∀ j, Stable (D j)]
variable (K : BUP U C) (L : BUP V D)
variable {X Y : DGCat.{0}}

/-- Evaluate at a component. -/
def small (i : I) : K.pre ⟶ C i := (K.eval i).arr

/-- Quotient arrow. -/
def promote : K.pre ⟶ K.cat := DMap.mk K.q

/-- Coming literally from the indicated components at the prequotient level.
This condition alone determines F uniquely. -/
def Exec (f : ∀ i, X ⟶ C i) (F : X ⟶ K.cat) : Prop :=
  ∃ g, (∀ i, g ≫ K.small i = f i) ∧ g ≫ K.promote = F

/-- Coming literally from the indicated diagram-valued components at the
prequotient level. This condition alone determines F uniquely. -/
def ExecD (S : Shape) (f : ∀ i, X ⟶ (S ⤇ C i)) (F : X ⟶ (S ⤇ K.cat)) : Prop :=
  ∃ g, (∀ i, g ≫ (K.small i).diag S = f i) ∧ g ≫ K.promote.diag S = F

local instance (X Y : DGCat.{0}) [Stable Y] : Nonempty (X ⟶ Y) :=
  (Stable.zero (C := X.bar ⤇ Y)).nonempty.map DMap.mk


/-- Assemble an arrow into K (valid under bulk condition). -/
def roll (f : ∀ i, X ⟶ C i) : X ⟶ K.cat := Classical.epsilon (K.Exec f)

/-- Assemble an arrow to diagrams in K (valid under vertex-wise bulk condition). -/
def rollD (S : Shape) (f : ∀ i, X ⟶ (S ⤇ C i)) : X ⟶ (S ⤇ K.cat) :=
  Classical.epsilon (K.ExecD S f)

/-- Assemble an arrow K→L from components on pre K. -/
def flow (f : ∀ j, K.pre ⟶ D j) : K.cat ⟶ L.cat :=
  Classical.epsilon fun F => L.Exec f (K.promote ≫ F)

/-- Assemble an arrow K→(S ⤇ L) from components on pre K. -/
def flowD (S : Shape) (f : ∀ j, K.pre ⟶ (S ⤇ D j)) : K.cat ⟶ (S ⤇ L.cat) :=
  Classical.epsilon fun F => L.ExecD S f (K.promote ≫ F)

/-- Assemble an arrow K→L from pointwise components. -/
def send (p : J → I) (f : ∀ j, C (p j) ⟶ D j) : K.cat ⟶ L.cat :=
  K.flow L fun j => K.small (p j) ≫ f j

/-- Assemble an arrow K→(S ⤇ L) from pointwise components. -/
def sendD (S : Shape) (p : J → I) (f : ∀ j, C (p j) ⟶ (S ⤇ D j)) :
    K.cat ⟶ (S ⤇ L.cat) :=
  K.flowD L S fun j => K.small (p j) ≫ f j


/-- Incoming pointwise arrows transport families of representatives. -/
structure Admits (p : J → I) (f : ∀ j, C (p j) ⟶ D j) : Prop where
  bulk (x : ∀ i, (C i).Obj) : K.Bulk x → L.Bulk (fun j => (f j).obj (x (p j)))
  neg (x : ∀ i, (C i).Obj) : K.Bulk x → K.Neg x → L.Neg (fun j => (f j).obj (x (p j)))

structure AdmitsD (S : Shape) (p : J → I) (f : ∀ j, C (p j) ⟶ (S ⤇ D j)) : Prop where
  bulk (x : ∀ i, (C i).Obj) : K.Bulk x → ∀ s,
    L.Bulk (fun j => ((f j).obj (x (p j))).ob s)
  neg (x : ∀ i, (C i).Obj) : K.Bulk x → K.Neg x → ∀ s,
    L.Neg (fun j => ((f j).obj (x (p j))).ob s)

/-- Specification of componentwise send, easy to compose. -/
abbrev Via (p : J → I) (f : ∀ j, C (p j) ⟶ D j) (F : K.cat ⟶ L.cat) : Prop :=
  L.Exec (fun j => K.small (p j) ≫ f j) (K.promote ≫ F)

abbrev ViaD (S : Shape) (p : J → I) (f : ∀ j, C (p j) ⟶ (S ⤇ D j))
    (F : K.cat ⟶ (S ⤇ L.cat)) : Prop :=
  L.ExecD S (fun j => K.small (p j) ≫ f j) (K.promote ≫ F)


/-- Eventually zero becomes zero in the quotient. -/
def Thin : Prop := ∀ x : K.pre.Obj, (∀ᶠ i in U.f, IsZero (x.1 i)) → K.Neg x.1

variable {K L} {a : ∀ i, X ⟶ C i} {A : X ⟶ K.cat}
variable {S : Shape} {b : ∀ i, X ⟶ (S ⤇ C i)} {B : X ⟶ (S ⤇ K.cat)}

theorem Exec.pre (h : K.Exec a A) (f : Y ⟶ X) :
    K.Exec (fun i => f ≫ a i) (f ≫ A) := by
  obtain ⟨g,t,rfl⟩ := h
  exact ⟨f ≫ g, by simp [t], Category.assoc ..⟩

theorem ExecD.pre (h : K.ExecD S b B) (f : Y ⟶ X) :
    K.ExecD S (fun i => f ≫ b i) (f ≫ B) := by
  obtain ⟨g,t,rfl⟩ := h
  exact ⟨f ≫ g, by simp [t], Category.assoc ..⟩

theorem Exec.diag (h : K.Exec a A) (S : Shape) :
    K.ExecD S (fun i => (a i).diag S) (A.diag S) := by
  obtain ⟨g,t,rfl⟩ := h
  exact ⟨g.diag S, fun _ => by simp only [← t,DMap.diag_comp], (DMap.diag_comp ..).symm⟩

theorem ExecD.vert (h : K.ExecD S b B) (v : S.Obj) :
    K.Exec (fun i => b i ≫ (vert _ v).arr) (B ≫ (vert _ v).arr) := by

  obtain ⟨g,t,rfl⟩ := h
  exact ⟨g ≫ (DG.vert _ v).arr, fun _ => by simp only [← t,Category.assoc,DMap.diag_vert],
    by rw [Category.assoc,Category.assoc,DMap.diag_vert]⟩

theorem ExecD.pull (h : K.ExecD S b B) {T : Shape} (r : T.Hom S) :
    K.ExecD T (fun i => b i ≫ (r.pull _).arr) (B ≫ (r.pull _).arr) := by
  obtain ⟨g,t,rfl⟩ := h
  exact ⟨g ≫ (r.pull _).arr, fun _ => by simp only [← t,Category.assoc,DMap.diag_pull],
    by rw [Category.assoc,Category.assoc,DMap.diag_pull]⟩

variable {p : J → I} {f : ∀ j, C (p j) ⟶ D j} {F : K.cat ⟶ L.cat}
variable {d : ∀ j, C (p j) ⟶ (S ⤇ D j)} {E : K.cat ⟶ (S ⤇ L.cat)}

theorem Via.after (v : K.Via L p f F) (h : K.Exec a A) :
    L.Exec (fun j => a (p j) ≫ f j) (A ≫ F) := by
  obtain ⟨g,t,rfl⟩ := h
  simpa only [← Category.assoc, t] using v.pre g

theorem ViaD.after (v : K.ViaD L S p d E) (h : K.Exec a A) :
    L.ExecD S (fun j => a (p j) ≫ d j) (A ≫ E) := by
  obtain ⟨g,t,rfl⟩ := h
  simpa only [← Category.assoc, t] using v.pre g


theorem Via.afterD (v : K.Via L p f F) (h : K.ExecD S b B) :
    L.ExecD S (fun j => b (p j) ≫ (f j).diag S) (B ≫ F.diag S) := by
  obtain ⟨g,t,rfl⟩ := h
  simpa only [DMap.diag_comp, ← Category.assoc, t] using (v.diag S).pre g

theorem ViaD.atV (v : K.ViaD L S p d E) (s : S.Obj) :
    K.Via L p (fun j => d j ≫ (vert _ s).arr) (E ≫ (vert _ s).arr) := by
  simpa only [Category.assoc] using v.vert s

variable {H : Type} {W : UFrame H} {T : H → DGCat.{0}} [∀ h, Stable (T h)]
  {M : BUP W T} {r : H → J} {g : ∀ h, D (r h) ⟶ T h} {G : L.cat ⟶ M.cat}

theorem Via.trans (v : K.Via L p f F) (w : L.Via M r g G) :
    K.Via M (p ∘ r) (fun h => f (r h) ≫ g h) (F ≫ G) := by
  simpa only [Category.assoc] using! w.after v

theorem ViaD.trans (v : K.ViaD L S p d E) (w : L.Via M r g G) :
    K.ViaD M S (p ∘ r) (fun h => d (r h) ≫ (g h).diag S) (E ≫ G.diag S) := by
  simpa only [Category.assoc] using! w.afterD v


theorem Via.transD {g : ∀ h, D (r h) ⟶ (S ⤇ T h)} {G : L.cat ⟶ (S ⤇ M.cat)}
    (v : K.Via L p f F) (w : L.ViaD M S r g G) :
    K.ViaD M S (p ∘ r) (fun h => f (r h) ≫ g h) (F ≫ G) := by
  simpa only [Category.assoc] using! w.after v

theorem Via.id (K : BUP U C) : K.Via K id (fun i => 𝟙 (C i)) (𝟙 _) :=
  ⟨𝟙 _, by simp, by simp⟩

end OAI.NumberTheory.Langlands.BUP
