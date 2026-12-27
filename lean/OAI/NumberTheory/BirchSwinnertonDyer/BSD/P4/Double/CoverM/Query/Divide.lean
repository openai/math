module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Query

/-!
# Dividing queries
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

variable {R : Realization} [R.World]
variable {α β I J K : Type} {v : Budget α} {w : Budget β}
variable {B : α → AxBlock ℝ I} {Z : α → AxBlock ℝ J} {U : α → AxBlock ℝ K}

open CategoryTheory.Preadditive

namespace Query
variable {q p r : Query R v B}

/-- Coefficients for transferring an approximate solution of p toward
a contribution to q. -/
structure Lane (q p : Query R v B) where
  i : q.A.obj ⟶ p.A.obj
  x : q.X.obj ⟶ p.X.obj
  y : p.Y.obj ⟶ q.Y.obj
  j : p.D.obj ⟶ q.D.obj
  left : q.a ≫ x = i ≫ p.a
  right : y ≫ q.b = p.b ≫ j
  lx : q.X.rig.Lift p.X.rig x
  ly : p.Y.rig.Lift q.Y.rig y

attribute [reassoc] Lane.left Lane.right

abbrev Var (q : Query R v B) := q.X.obj ⟶ q.Y.obj

abbrev res (q : Query R v B) (f : q.Var) := q.d - q.a ≫ f ≫ q.b

abbrev Lane.mass (c : Lane q p) := c.i ≫ p.d ≫ c.j
abbrev Lane.send (c : Lane q p) (f : p.Var) : q.Var := c.x ≫ f ≫ c.y

lemma Lane.lift (c : Lane q p) {f : p.Var} (hf : p.X.rig.Lift p.Y.rig f) :
    q.X.rig.Lift q.Y.rig (c.send f) :=
  c.lx.comp (hf.comp c.ly)

lemma Lane.bill (c : Lane q p) (f : p.Var) :
    c.mass - q.a ≫ c.send f ≫ q.b = c.i ≫ p.res f ≫ c.j := by
  simp only [mass, send, res, Category.assoc, c.left_assoc, c.right, sub_comp, comp_sub]

lemma Lane.bills (c : Lane q p) (d : Lane q r) (h : c.mass + d.mass = q.d)
    (f : p.Var) (g : r.Var) :
    q.res (c.send f + d.send g) = c.i ≫ p.res f ≫ c.j + d.i ≫ r.res g ≫ d.j := by
  rw [res, add_comp, comp_add, ← h, ← c.bill, ← d.bill]
  abel

lemma Lane.toll (c : Lane q p) (f : p.Var) (s : Sonde R v B) :
    s.sense.len.rk ((c.i ≫ p.res f ≫ c.j) s) ≤ s.sense.len.rk (p.res f s) :=
  (s.sense.len.rk_comp_le_right (c.i s) (p.res f s ≫ c.j s)).trans
    (s.sense.len.rk_comp_le_left ..)

/-- Suffices to solve p. -/
def Via (q p : Query R v B) : Prop := ∃ c : Lane q p, c.mass = q.d

/-- Suffices to solve p and r. -/
def Both (q p r : Query R v B) : Prop :=
  ∃ c : Lane q p, ∃ d : Lane q r, c.mass + d.mass = q.d

lemma Via.approx (h : q.Via p) {e} (hp : p.Approx e) : q.Approx e := by
  obtain ⟨c,h⟩ := h
  obtain ⟨f,hf,d⟩ := hp
  refine ⟨_, c.lift hf, fun s => ?_⟩
  rw [← h, c.bill]
  exact (c.toll f s).trans (d s)

@[instance_reducible]
def Lane.trans (c : Lane q p) (d : Lane p r) : Lane q r where
  i := c.i ≫ d.i
  x := c.x ≫ d.x
  y := d.y ≫ c.y
  j := d.j ≫ c.j
  left := by rw [c.left_assoc, d.left, Category.assoc]
  right := by rw [Category.assoc, c.right, d.right_assoc]
  lx := c.lx.comp d.lx
  ly := d.ly.comp c.ly

lemma Lane.mass_trans (c : Lane q p) (d : Lane p r) :
    (c.trans d).mass = c.i ≫ d.mass ≫ c.j := by
  simp [trans, mass]

lemma Via.trans (h : q.Via p) (k : p.Via r) : q.Via r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  exact ⟨c.trans d, by rw [Lane.mass_trans, k]; exact h⟩

lemma Via.both {q' : Query R v B} (k : q'.Via q) (h : q.Both p r) : q'.Both p r := by
  obtain ⟨d,k⟩ := k
  obtain ⟨a,b,h⟩ := h
  refine ⟨d.trans a, d.trans b, ?_⟩
  rw [Lane.mass_trans, Lane.mass_trans, ← comp_add, ← add_comp, h]
  exact k

lemma Both.via {p' r'} (h : q.Both p r) (k : p.Via p') (l : r.Via r') : q.Both p' r' := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,k⟩ := k
  obtain ⟨d,l⟩ := l
  exact ⟨a.trans c, b.trans d, by rw [Lane.mass_trans, Lane.mass_trans, k, l]; exact h⟩

variable (q) (h : ∀ i, Forked (Z i).s (B i).s (U i).s)
    {H S : Token R v Z} {a : H.obj ⟶ S.obj} {b : S.obj ⟶ H.obj}

@[instance_reducible]
def path (ha : H.rig.Lift S.rig a) (hb : S.rig.Lift H.rig b) :
    (q.tensor h H).Lane (q.tensor h S) where
  i := (Seen.tensor h).map a (𝟙 q.A.obj)
  x := (Seen.tensor h).map a (𝟙 q.X.obj)
  y := (Seen.tensor h).map b (𝟙 q.Y.obj)
  j := (Seen.tensor h).map b (𝟙 q.D.obj)
  left := by simp [tensor, Token.tensor, BiAdd.comp_map]
  right := by simp [tensor, Token.tensor, BiAdd.comp_map]
  lx := ha.tensor _ q.X.rig.lift_id
  ly := hb.tensor _ q.Y.rig.lift_id

lemma path_mass (ha : H.rig.Lift S.rig a) (hb : S.rig.Lift H.rig b) :
    (q.path h ha hb).mass = (Seen.tensor h).map (a ≫ b) q.d := by
  simp [Lane.mass, path, tensor, Token.tensor, BiAdd.comp_map]

lemma via_tensor (e : H.Twin S) :
    (q.tensor h H).Via (q.tensor h S) :=
  let ⟨e,g⟩ := e
  ⟨q.path h g.hom g.inv, by rw [path_mass, e.hom_inv_id]; rfl⟩

lemma both_tensor {T} (e : H.Split S T) :
    (q.tensor h H).Both (q.tensor h S) (q.tensor h T) :=
  let ⟨_,_,_,_,ha,hb,hc,hd,g⟩ := e
  ⟨q.path h ha hb, q.path h hc hd, by
    rw [path_mass, path_mass, ← BiAdd.map_add₁, g]; rfl⟩

lemma via_iso (q p : Query R v B)
    (i : q.A.obj ≅ p.A.obj) (x : q.X.obj ≅ p.X.obj) (y : q.Y.obj ≅ p.Y.obj)
    (j : q.D.obj ≅ p.D.obj)
    (ex : q.X.rig.LIso p.X.rig x)
    (ey : q.Y.rig.LIso p.Y.rig y)
    (ha : q.a ≫ x.hom = i.hom ≫ p.a)
    (hb : q.b ≫ j.hom = y.hom ≫ p.b)
    (hd : q.d ≫ j.hom = i.hom ≫ p.d) :
    q.Via p ∧ p.Via q := by
  have a : p.a ≫ x.inv = i.inv ≫ q.a := by
    rw [← cancel_mono x.hom]
    simp [ha]
  have b : y.inv ≫ q.b = p.b ≫ j.inv := by
    rw [← cancel_mono j.hom]
    simp [hb]
  refine ⟨⟨⟨_,_,_,_,ha,b,ex.hom,ey.inv⟩,?_⟩,
    ⟨⟨_,_,_,_,a,hb.symm,ex.inv,ey.hom⟩,?_⟩⟩
  · change i.hom ≫ p.d ≫ j.inv = _
    rw [← Category.assoc, ← hd]
    simp
  · change i.inv ≫ q.d ≫ j.hom = _
    simp [hd]

variable (H) (ρ : β → α) (le : (v.comp ρ).Le w)

private def tc (x : Token R v B) :
    ((x.tensor h H).pull ρ le).obj ≅
      ((x.pull ρ le).tensor (U := fun i => U (ρ i)) (fun i => h (ρ i)) (H.pull ρ le)).obj :=
  .refl _

private lemma tc_lift (x : Token R v B) :
    ((x.tensor h H).pull ρ le).rig.LIso
      ((x.pull ρ le).tensor (U := fun i => U (ρ i)) (fun i => h (ρ i)) (H.pull ρ le)).rig
      (tc h H ρ le x) :=
  Rig.lIso_tensor_pull h ρ le H.represented x.represented

private lemma tc_nat (X Y : Token R v B) (f : X.obj ⟶ Y.obj) :
    (Seen.pull w ρ).map ((Seen.tensor h).map (𝟙 H.obj) f) ≫ (tc h H ρ le Y).hom =
    (tc h H ρ le X).hom ≫
      (Seen.tensor (D := fun i => U (ρ i)) (fun i => h (ρ i))).map
        (𝟙 (H.pull ρ le).obj) ((Seen.pull w ρ).map f) := by
  exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma via_pull_tensor :
    let t := (q.tensor h H).pull ρ le
    let s := (q.pull ρ le).tensor (U := fun i => U (ρ i)) (fun i => h (ρ i)) (H.pull ρ le)
    t.Via s ∧ s.Via t := by
  intro t s
  exact via_iso t s
    (tc h H ρ le q.A) (tc h H ρ le q.X) (tc h H ρ le q.Y) (tc h H ρ le q.D)
    (tc_lift h H ρ le q.X) (tc_lift h H ρ le q.Y)
    (tc_nat h H ρ le q.A q.X q.a) (tc_nat h H ρ le q.Y q.D q.b) (tc_nat h H ρ le q.A q.D q.d)

lemma grow_pull (sub : ∀ i, (B i).s ⊆ (U i).s) {e : β → ℝ}
    (g : ((q.pull ρ le).grow (U := fun i => U (ρ i)) (fun i => sub (ρ i))).Approx e) :
    ((q.grow sub).pull ρ le).Approx e := by
  obtain ⟨f,l,rk⟩ := g
  exact ⟨f, l.replace
    (Rig.lIso_grow_pull id .rfl sub ρ le le .rfl q.X.represented).symm
    (Rig.lIso_grow_pull id .rfl sub ρ le le .rfl q.Y.represented).symm, rk⟩

variable {q}

lemma Approx.pull {e} (g : q.Approx e) : (q.pull ρ le).Approx (e ∘ ρ) :=
  let ⟨_,l,rk⟩ := g
  ⟨_, l.pull ρ le, fun s => rk (s.over v B ρ)⟩

end Query

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
