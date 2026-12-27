module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.IdemSplit


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {n m k : Node} {live : Set ℝ}
variable {C : Type*} [Category* C]

/-- Same restriction arrow, in a wider domain. Identity definitionally,
to ease composition. -/
abbrev widenHom (h : n ≤ m) {a b : n.Site live} (f : a ⟶ b) :
    upSite h a ⟶ upSite h b := f

/-- Restriction of systems from a wider palette and horizon.
Defeq the corresponding `Stars.restrict`. -/
abbrev narrow (h : n ≤ m) : (m.Site live ⥤ C) ⥤ (n.Site live ⥤ C) where
  obj X :=
    { obj := fun a => X.obj (upSite h a)
      map := fun f => X.map (widenHom h f)
      map_id := fun a => X.map_id (upSite h a)
      map_comp := fun f g => X.map_comp (widenHom h f) (widenHom h g) }
  map τ :=
    { app := fun a => τ.app (upSite h a)
      naturality := fun _ _ f => τ.naturality (widenHom h f) }
  map_id _ := rfl
  map_comp _ _ := rfl

variable [Abelian C]
namespace Transport

variable (X : Transport n) (P : Venue live C n)
variable {a b c : n.Site live}

/-- Restriction twisted by transport, on the full underlying objects. -/
def arrow (h : a ≤ b) :
    (P.V a).obj X.A ⟶ (P.V b).obj X.A :=
  P.res h X.A ≫ P.act b (X.turn b.val.face a.val.root b.val.root)

@[reassoc]
lemma arrow_comp (h : a ≤ b) (h' : b ≤ c) :
    X.arrow P h ≫ X.arrow P h' = X.arrow P (h.trans h') := by
  have ha := h.1 a.val.root_mem
  have hb := b.val.root_mem
  have hc := c.val.root_mem
  unfold arrow
  rw [Category.assoc, P.act_res_assoc h' (X.label ha hb), P.res_comp_assoc,
    P.act_comp c ((X.label ha hb).mono le_rfl h'.1) (X.label (h'.1 hb) hc)]
  congr 1
  exact P.act_eq _ (X.comp h'.1 ha hb hc)

def projector (a : n.Site live) :=
  P.act a (X.turn a.val.face a.val.root a.val.root)

@[simp] lemma arrow_self (a : n.Site live) :
    X.arrow P (le_refl a) = X.projector P a := by
  simp [arrow, projector]

@[reassoc] lemma projector_arrow (h : a ≤ b) :
    X.projector P a ≫ X.arrow P h = X.arrow P h := by
  rw [← arrow_self, arrow_comp]

@[reassoc] lemma arrow_projector (h : a ≤ b) :
    X.arrow P h ≫ X.projector P b = X.arrow P h := by
  rw [← arrow_self, arrow_comp]

@[reassoc] lemma projector_idem (a : n.Site live) :
    X.projector P a ≫ X.projector P a = X.projector P a := by
  rw [← arrow_self, arrow_comp]

lemma projector_full (a : n.Site live) (e : X.full = true) :
    X.projector P a = 𝟙 _ := by
  rw [projector, P.act_eq (g := fun _ => 𝟙 _) _ (X.full_turn e a.val.root_mem)]
  simp

/-- The sector as a retract; if full, definitionally the original. -/
abbrev split (a : n.Site live) : IdemSplit (X.projector P a) :=
  .flag (X.projector_idem P a) X.full (X.projector_full P a)

def rmap (f : a ⟶ b) : (X.split P a).obj ⟶ (X.split P b).obj :=
  (X.split P _).map (X.split P _) (X.arrow P (leOfHom f))

/-- The transported system. -/
abbrev system : n.Site live ⥤ C where
  obj a := (X.split P a).obj
  map := X.rmap P
  map_id a := by rw [rmap, arrow_self, IdemSplit.map_e]
  map_comp f g := by unfold rmap; rw [IdemSplit.map_map, projector_arrow, arrow_comp]

@[reassoc]
lemma π_map (f : a ⟶ b) :
    (X.split P a).π ≫ (X.system P).map f =
      X.arrow P (leOfHom f) ≫ (X.split P b).π :=
  (X.split P a).π_map _ _ (by rw [projector_arrow_assoc])

@[reassoc]
lemma map_ι (f : a ⟶ b) :
    (X.system P).map f ≫ (X.split P b).ι =
      (X.split P a).ι ≫ X.arrow P (leOfHom f) :=
  (X.split P a).map_ι _ _ (by rw [arrow_projector])

lemma sandwich (f : a ⟶ b) :
    (X.split P a).π ≫ (X.system P).map f ≫ (X.split P b).ι =
      X.arrow P (leOfHom f) := by
  rw [map_ι, IdemSplit.π_ι_assoc, projector_arrow]

lemma arrow_fixed (h : a ≤ b) (hr : a.val.root = b.val.root) :
    X.arrow P h = P.res h X.A ≫ X.projector P b := by
  rw [arrow, hr, projector]

@[reassoc]
lemma π_map_fixed (f : a ⟶ b) (hr : a.val.root = b.val.root) :
    (X.split P a).π ≫ (X.system P).map f =
      P.res (leOfHom f) X.A ≫ (X.split P b).π := by
  rw [π_map, arrow_fixed _ _ _ hr, Category.assoc, IdemSplit.e_π]

lemma projector_res (h : a ≤ b) (hf : a.val.face = b.val.face)
    (hr : a.val.root = b.val.root) :
    X.projector P a ≫ P.res h X.A = P.res h X.A ≫ X.projector P b := by
  rw [projector, P.act_res h (X.label a.val.root_mem a.val.root_mem), hr, hf, projector]

lemma retract_comm (f : a ⟶ b) (hf : a.val.face = b.val.face)
    (hr : a.val.root = b.val.root) :
    (X.split P a).retract.Comm (X.split P b).retract
      ((X.system P).map f) (P.res (leOfHom f) X.A) where
  r := (X.π_map_fixed P f hr).symm
  i := by
    change _ = _ ≫ (X.split P b).ι
    rw [X.map_ι, X.arrow_fixed P _ hr, ← X.projector_res P _ hf hr,
      IdemSplit.ι_e_assoc]

namespace Hom
variable {X} {Y : Transport m} {Z : Transport k}
  {P} {Q : Venue live C m} {R : Venue live C k}
variable (f : Hom X Y) (p : P.Flow Q)

/-- Arrow on full underlying objects, at a common star. -/
def entry (a : n.Site live) :
    (P.V a).obj X.A ⟶ (Q.V (upSite p.le a)).obj Y.A :=
  p.push a X.A ≫ Q.act (upSite p.le a) (f.coeff a.val.face a.val.root)

@[reassoc]
lemma entry_projector (a : n.Site live) :
    f.entry p a ≫ Y.projector Q (upSite p.le a) = f.entry p a := by
  have ha := a.val.root_mem
  rw [entry, Category.assoc, projector, Q.act_comp _ (f.label ha) (Y.label ha ha)]
  congr 1
  exact Q.act_eq _ (f.right ha)

@[reassoc]
lemma projector_entry (a : n.Site live) :
    X.projector P a ≫ f.entry p a = f.entry p a := by
  have ha := a.val.root_mem
  have hx := X.label ha ha
  rw [entry, projector, p.act_push_assoc a hx,
    Q.act_comp _ (hx.mono p.le le_rfl) (f.label ha)]
  congr 1
  exact Q.act_eq _ (f.left ha)

@[reassoc]
lemma entry_arrow (h : a ≤ b) :
    f.entry p a ≫ Y.arrow Q (show upSite p.le a ≤ upSite p.le b from h) =
      X.arrow P h ≫ f.entry p b := by
  have ha := a.val.root_mem
  have hb := b.val.root_mem
  have hx := X.label (h.1 ha) hb
  have hy := Y.label (h.1 ha) hb
  simp only [entry, arrow, Category.assoc]
  rw [Q.act_res_assoc _ (f.label ha), Q.act_comp _ ((f.label ha).mono le_rfl h.1) hy,
    p.act_push_assoc _ hx, p.res_push_assoc, Q.act_comp _ (hx.mono p.le le_rfl) (f.label hb)]
  congr 2
  exact Q.act_eq _ (f.natural h.1 ha hb)

def app (a : n.Site live) :
    (X.system P).obj a ⟶ (Y.system Q).obj (upSite p.le a) :=
  (X.split P a).map (Y.split Q _) (f.entry p a)

@[reassoc]
lemma π_app (a : n.Site live) :
    (X.split P a).π ≫ f.app p a = f.entry p a ≫ (Y.split Q (upSite p.le a)).π :=
  (X.split P a).π_map _ _ (by rw [projector_entry_assoc])

@[reassoc]
lemma app_ι (a : n.Site live) :
    f.app p a ≫ (Y.split Q (upSite p.le a)).ι = (X.split P a).ι ≫ f.entry p a :=
  (X.split P a).map_ι _ _ (by rw [entry_projector])

lemma sandwich (a : n.Site live) :
    (X.split P a).π ≫ f.app p a ≫ (Y.split Q (upSite p.le a)).ι =
      f.entry p a := by
  rw [app_ι, IdemSplit.π_ι_assoc, projector_entry]

@[reassoc]
lemma app_naturality (u : a ⟶ b) :
    (X.system P).map u ≫ f.app p b =
      f.app p a ≫ (Y.system Q).map (widenHom p.le u) := by
  rw [← cancel_epi (X.split P a).π, π_map_assoc, π_app, π_app_assoc, π_map,
    entry_arrow_assoc]

/-- Map of systems over a node increase. -/
abbrev systemMap : X.system P ⟶ (narrow p.le).obj (Y.system Q) where
  app := f.app p
  naturality _ _ := f.app_naturality p

lemma app_ext (g : Hom X Y) (a : n.Site live)
    (h : ∀ x, Good a.val x → f.coeff a.val.face a.val.root x = g.coeff a.val.face a.val.root x) :
    f.app p a = g.app p a := by
  have ha := a.val.root_mem
  rw [app, entry, Q.act_ext _ (f.label ha) (g.label ha) h]
  rfl

lemma id_entry (a : n.Site live) :
    (id X).entry (.refl P) a = X.projector P a := by
  rw [entry, Venue.Flow.refl_push, Category.id_comp, id_coeff, projector]

lemma id_app (a : n.Site live) :
    (id X).app (.refl P) a = 𝟙 ((X.system P).obj a) := by
  rw [app, id_entry, IdemSplit.map_e]

variable (g : Hom Y Z) (q : Q.Flow R)

lemma trans_entry (a : n.Site live) :
    (f.trans g).entry (p.trans q) a = f.entry p a ≫ g.entry q (upSite p.le a) := by
  have ha := a.val.root_mem
  simp only [entry, Category.assoc]
  rw [q.act_push_assoc _ (f.label ha),
    R.act_comp _ ((f.label ha).mono q.le le_rfl) (g.label ha)]
  rfl

lemma trans_app (a : n.Site live) :
    (f.trans g).app (p.trans q) a = f.app p a ≫ g.app q (upSite p.le a) := by
  rw [← cancel_epi (X.split P a).π, π_app, π_app_assoc, π_app, trans_entry, Category.assoc]

end Hom
end Transport

namespace Route
variable {X : Station n} {Y : Station m} {Z : Station k}
  {P : Venue live C n} {Q : Venue live C m} {R : Venue live C k}
  (r : Route X Y) (s : Route Y Z) (p : P.Flow Q) (q : Q.Flow R)

lemma trans_app (a : n.Site live) :
    (r.trans s).transport.app (p.trans q) a =
      r.transport.app p a ≫ s.transport.app q (upSite p.le a) :=
  ((r.trans s).transport.app_ext _ _ _ (fun x _ =>
    r.trans_transport_coeff s a.val.root_mem x)).trans
      (r.transport.trans_app p s.transport q a)

lemma Matched.entry {r : Route X Y} (e : r.Matched) (a : n.Site live) :
    r.transport.entry p a = p.push a X.A ≫
      (Q.V (upSite p.le a)).map r.ab ≫ Y.transport.projector Q (upSite p.le a) := by
  have ha := a.val.root_mem
  rw [Transport.Hom.entry, Transport.projector, Q.map_act _ (Y.transport.label ha ha)]
  congr 1
  refine Q.act_eq _ (fun x => ?_)
  rw [Y.transport_turn ha]
  exact e.turn ha x

@[reassoc] lemma Matched.π_app {r : Route X Y} (e : r.Matched) (a : n.Site live) :
    (X.transport.split P a).π ≫ r.transport.app p a = p.push a X.A ≫
      (Q.V (upSite p.le a)).map r.ab ≫ (Y.transport.split Q (upSite p.le a)).π := by
  rw [Transport.Hom.π_app, e.entry, Category.assoc, Category.assoc, IdemSplit.e_π]

end Route

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
  (s : Seat n ι) (r : Dial ι T) {M N : FRep T}
  (P : Venue live C n) (a : n.Site live)

lemma projector_station (M : FRep T) :
    (s.station r M).transport.projector P a = P.act a (s.marker a.val.face M.ab) :=
  P.act_eq a ((s.station r M).transport_turn a.val.root_mem)

lemma projector_station_comm (u : M.ab ⟶ N.ab) :
    (s.station r M).transport.projector P a ≫ (P.V a).map u =
      (P.V a).map u ≫ (s.station r N).transport.projector P a := by
  rw [projector_station, projector_station, P.act_map (s.label_marker _ _),
    P.map_act _ (s.label_marker _ _)]
  exact P.act_eq a fun _ => s.marker_comm u

abbrev coeffApp (f : M ⟶ N) :
    ((s.station r M).transport.system P).obj a ⟶
      ((s.station r N).transport.system P).obj a :=
  (s.coeff r f).transport.app (.refl P) a

@[reassoc]
lemma π_coeffApp (f : M ⟶ N) :
    ((s.station r M).transport.split P a).π ≫ s.coeffApp r P a f =
      (P.V a).map ((FRep.forgetAb T).map f) ≫ ((s.station r N).transport.split P a).π :=
  ((s.matched_coeff r f).π_app _ a).trans (Category.id_comp _)

lemma coeff_comm (f : M ⟶ N) :
    ((s.station r M).transport.split P a).retract.Comm
      ((s.station r N).transport.split P a).retract
      (s.coeffApp r P a f)
      ((P.V a).map ((FRep.forgetAb T).map f)) where
  r := (s.π_coeffApp r P a f).symm
  i := by
    change ((s.station r M).transport.split P a).ι ≫ _ =
      _ ≫ ((s.station r N).transport.split P a).ι
    rw [← cancel_epi ((s.station r M).transport.split P a).π, IdemSplit.π_ι_assoc,
      π_coeffApp_assoc, IdemSplit.π_ι]
    exact s.projector_station_comm r P a _

/-- Twisted system as a functor of coefficients. -/
abbrev systems : FRep T ⥤ n.Site live ⥤ C where
  obj N := (s.station r N).transport.system P
  map f := (s.coeff r f).transport.systemMap (.refl P)
  map_id M := by
    ext b
    change s.coeffApp r P b (𝟙 M) = 𝟙 _
    rw [← cancel_epi ((s.station r M).transport.split P b).π, s.π_coeffApp,
      (FRep.forgetAb T).map_id, (P.V b).map_id, Category.id_comp, Category.comp_id]
  map_comp {M _ _} f g := by
    ext b
    change s.coeffApp r P b (f ≫ g) = s.coeffApp r P b f ≫ s.coeffApp r P b g
    rw [← cancel_epi ((s.station r M).transport.split P b).π, s.π_coeffApp,
      s.π_coeffApp_assoc, s.π_coeffApp, (FRep.forgetAb T).map_comp,
      (P.V b).map_comp, Category.assoc]

instance : (s.systems r P).Additive where
  map_add {M _} f g := by
    ext b
    change s.coeffApp r P b (f + g) = s.coeffApp r P b f + s.coeffApp r P b g
    rw [← cancel_epi ((s.station r M).transport.split P b).π, Preadditive.comp_add,
      s.π_coeffApp, s.π_coeffApp, s.π_coeffApp, (FRep.forgetAb T).map_add,
      (P.V b).map_add, Preadditive.add_comp]

end Seat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
