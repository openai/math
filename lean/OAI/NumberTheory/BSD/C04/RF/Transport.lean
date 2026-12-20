module
public import OAI.NumberTheory.BSD.C04.BDiag.Transport
public import OAI.NumberTheory.BSD.C04.RF.Scalars
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
import OAI.NumberTheory.BSD.C04.RF.Action
import OAI.NumberTheory.BSD.Cat.Zero
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Limits of restriction families

Assuming `h : P.RFProps V V'` (preservation of restriction families;
establishing it is a separate task), construct

* `h.rf`, an exact transport on the restriction stages, defined on all
  families bounded in volume along the ultrafilter;
* `h.limit` (volumes converge);
* `h.sqC`, `h.sqG`, compatibility squares with the vertex functors;
* `h.linear` assuming coherent transport linear.

Stage links are interchangeable with diagram links via `h.link` and
`h.dlink`. All of this is before trimming.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC.Transport

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
variable [∀ n, (A n).Tensor] [B.Tensor] {pr : Set Nat.Primes}

section Diagrams

variable {P : Transport u A B}

namespace DLink

theorem rel_rad {T : ∀ n, RadDiag (A n) pr} {T' : RadDiag B pr}
    (l : P.DLink T T') (p : pr) {a b : ℝ} (h : a ≤ b) :
    (l.app a).relHom (l.app b) (fun n => (T n).rad p h) (T'.rad p h) := l.arrow _

variable {X : ∀ n, RDiag (A n) pr} {X' : RDiag B pr} (l : P.DLink X X')

abbrev tape (w : ℝ) : P.Link (fun n => (X n).tape w) (X'.tape w) := l.app (.tape w)
abbrev slot (B : Box) (w : ℝ) : P.Link (fun n => (X n).slot B w) (X'.slot B w) := l.app (.slot B w)

theorem rel_eval (B : Box) (w : ℝ) :
    (l.tape w).relHom (l.slot B w) (fun n => (X n).eval B w) (X'.eval B w) := l.arrow _

theorem rel_res {B C : Box} (h : C ≤ B) (w : ℝ) :
    (l.slot B w).relHom (l.slot C w) (fun n => (X n).res h w) (X'.res h w) := l.arrow _

theorem rel_trad (p : pr) {a b} (h : a ≤ b) :
    (l.tape a).relHom (l.tape b) (fun n => (X n).trad p h) (X'.trad p h) := l.arrow _

theorem rel_srad (B : Box) (p : pr) {a b} (h : a ≤ b) :
    (l.slot B a).relHom (l.slot B b) (fun n => (X n).srad B p h) (X'.srad B p h) := l.arrow _

abbrev row (r : Option Box) : P.DLink (fun n => (X n).row r) (X'.row r) where
  app w := l.app ⟨r,w⟩
  arrow e := l.arrow (.rad r e)

abbrev tapeRad : P.DLink (fun n => (X n).tapeRad) X'.tapeRad := l.row none
abbrev slotRad (B : Box) : P.DLink (fun n => (X n).slotRad B) (X'.slotRad B) := l.row B

include l

theorem tendsto_rho : Tendsto (fun n => (X n).rho) u (𝓝 X'.rho) :=
  (l.tape 1).tendsto_rank

end DLink
end Diagrams

/-- Restriction preservation properties for transport. -/
structure RFProps (P : Transport u A B) (V : ∀ n, PlaceEnv (A n) pr)
    (V' : PlaceEnv B pr) : Prop where
  ui {X : ∀ n, RDiag (A n) pr}
    (hx : ∀ n, (X n).Full (V n))
    (hb : ∃ r, ∀ᶠ n in (u : Filter ι), (X n).rho ≤ r) : BDiag.UI u X
  full {X : ∀ n, RDiag (A n) pr} {x} (l : P.DLink X x)
    (hx : ∀ n, (X n).Full (V n)) : x.Full V'

variable [∀ n, (A n).RFExact] [B.RFExact]
variable {V : ∀ n, PlaceEnv (A n) pr} {V' : PlaceEnv B pr}
variable {P : Transport u A B}

namespace RFProps

variable (h : P.RFProps V V')
variable {X Y Z : ∀ n, (rfStage (V n)).Obj} {x y : (rfStage V').Obj}

omit [B.RFExact] in
theorem ui_rf (h : P.RFProps V V')
    (hb : ∃ r, ∀ᶠ n in (u : Filter ι), (X n).vol ≤ r) :
    BDiag.UI u (fun n => (X n).rf) :=
  h.ui (fun n => (X n).rfFull) (by simpa using hb)

@[implicit_reducible]
def obj (hx : ∃ r, ∀ᶠ n in (u : Filter ι), (X n).vol ≤ r) : (rfStage V').Obj :=
  (P.diagram (h.ui_rf hx)).rfObj (h.full (P.droot _) (fun n => (X n).rfFull))

omit [B.RFExact] in
theorem adm_zero_aux (hx : ∀ n, Subsingleton (X n)) :
    ∃ r, ∀ᶠ n in (u : Filter ι), (X n).vol ≤ r :=
  ⟨0, .of_forall fun n => (vol_eq_zero_of_subsingleton (hx n)).le⟩

@[implicit_reducible]
def rf : Stage.Transport (fun n => rfStage (V n)) (rfStage V') where
  adm X := ∃ r, ∀ᶠ n in (u : Filter ι), (X n).vol ≤ r
  adm_prod := by
    rintro X Y ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, ?_⟩
    filter_upwards [hr, hs] with n hn hm
    rw [vol_prod]
    exact add_le_add hn hm
  adm_zero hx := adm_zero_aux hx
  adm_iso := by
    rintro X Y ⟨r, hr⟩ e
    exact ⟨r, hr.mono fun n hn => (e n).vol_eq.ge.trans hn⟩
  obj hx := h.obj hx
  map hx hy f := ofRFHom (h.obj hx) (h.obj hy)
    ((P.droot (h.ui_rf hx)).map (P.droot (h.ui_rf hy)) (fun n => (f n).rf))
  map_id hx := Hom.rf_injective (by simp; rfl)
  map_add hx hy f g := Hom.rf_injective (by
    simp only [rf_ofRFHom, Pi.add_apply, Hom.rf_add]
    exact (P.droot (h.ui_rf hx)).map_add (P.droot (h.ui_rf hy)) _ _)
  map_comp hx hy hz g f := Hom.rf_injective (by
    simp only [rf_ofRFHom, Hom.rf_comp]
    exact (P.droot (h.ui_rf hx)).map_comp (P.droot (h.ui_rf hy))
      (P.droot (h.ui_rf hz)) _ _)

abbrev droot (hx : h.rf.adm X) :
    P.DLink (fun n => (X n).rf) (h.rf.obj hx).rf :=
  P.droot (h.ui_rf hx)

theorem rf_map (hx : h.rf.adm X) (hy : h.rf.adm Y) (f : ∀ n, X n ⟶ₒ Y n) :
    (h.rf.map hx hy f).rf = (h.droot hx).map (h.droot hy) (fun n => (f n).rf) :=
  rf_ofRFHom _ _ _

theorem rel_map (hx : h.rf.adm X) (hy : h.rf.adm Y) (f : ∀ n, X n ⟶ₒ Y n) :
    (h.droot hx).relHom (h.droot hy) (fun n => (f n).rf) (h.rf.map hx hy f).rf := by
  rw [rf_map]; exact (h.droot hx).rel_map _ _

theorem adm_iff :
    h.rf.adm X ↔ ∃ r, ∀ᶠ n in (u : Filter ι), (X n).vol ≤ r :=
  Iff.rfl

instance : h.rf.Exact where
  adm_sub hx U := by
    obtain ⟨r,hr⟩ := hx
    exact ⟨r, hr.mono fun n hn => ((U n).vol_sub.le.trans (U n).len_le_vol).trans hn⟩
  adm_quot hx U := by
    obtain ⟨r,hr⟩ := hx
    exact ⟨r, hr.mono fun n hn => (U n).vol_quot.le.trans
      ((sub_le_self _ (U n).len_nonneg).trans hn)⟩
  map_exact hx hy hz f g he := by
    apply (rfG V' (.tape 1)).reflect_exact
    exact (h.rel_map hx hy f (.tape 1)).fiber.exact (h.rel_map hy hz g (.tape 1)).fiber
      (fun n => (rfG (V n) (.tape 1)).map_exact (he n))

@[implicit_reducible]
def dlink (l : h.rf.Link X x) : P.DLink (fun n => (X n).rf) x.rf :=
  (h.droot l.adm).relink l.iso.rf

theorem limit : h.rf.Limit u where
  scale_pos _ := one_pos
  tendsto_vol l := by simpa using (h.dlink l).tendsto_rho

theorem adm (l : P.DLink (fun n => (X n).rf) x.rf) : h.rf.adm X := by
  have ht : Tendsto (fun n => (X n).vol) u (𝓝 x.vol) := by simpa using l.tendsto_rho
  exact ⟨_,ht.eventually (ge_mem_nhds (lt_add_one _))⟩

def link (l : P.DLink (fun n => (X n).rf) x.rf) : h.rf.Link X x :=
  ⟨h.adm l, ofRFIso _ _ l.iso⟩

@[simp] theorem link_iso_rf (l : P.DLink (fun n => (X n).rf) x.rf) :
    (h.link l).iso.rf = (h.droot (h.adm l)).change l :=
  (rf_ofRFIso _ _ _).trans l.droot_change.symm

@[simp] theorem dlink_link (l : P.DLink (fun n => (X n).rf) x.rf) :
    h.dlink (h.link l) = l := by
  rw [dlink, link_iso_rf, DLink.relink_change]

@[simp] theorem link_dlink (l : h.rf.Link X x) : h.link (h.dlink l) = l := by
  apply Stage.Transport.Link.ext
  apply Iso.rf_injective
  rw [link_iso_rf, dlink, DLink.change_relink]

@[simp] theorem link_droot (hx : h.rf.adm X) :
    h.link (h.droot hx) = h.rf.root hx := by
  apply Stage.Transport.Link.ext
  apply Iso.rf_injective
  simp [Stage.Transport.root]

@[simp] theorem dlink_root (hx : h.rf.adm X) :
    h.dlink (h.rf.root hx) = h.droot hx := by
  rw [← link_droot, dlink_link]

@[simp] theorem rf_map_link (l : P.DLink (fun n => (X n).rf) x.rf)
    (m : P.DLink (fun n => (Y n).rf) y.rf)
    (f : ∀ n, X n ⟶ₒ Y n) :
    ((h.link l).map (h.link m) f).rf = l.map m (fun n => (f n).rf) := by
  apply BDiag.Iso.cancel_right (h.link l).iso.rf _ _ |>.mp
  rw [Iso.rf_hom, ← Hom.rf_comp, ← ((h.link l).rel_map (h.link m) f).comm, Hom.rf_comp,
    ← Iso.rf_hom, ← Iso.rf_hom, h.rf_map, link_iso_rf, link_iso_rf]
  exact (h.droot (h.adm l)).change_map _ _ _ _

theorem rf_map_dlink (l : h.rf.Link X x) (m : h.rf.Link Y y) (f : ∀ n, X n ⟶ₒ Y n) :
    (l.map m f).rf = (h.dlink l).map (h.dlink m) (fun n => (f n).rf) := by
  rw [← h.rf_map_link, link_dlink, link_dlink]

@[simp] theorem link_relHom (l : P.DLink (fun n => (X n).rf) x.rf)
    (m : P.DLink (fun n => (Y n).rf) y.rf)
    (f : ∀ n, X n ⟶ₒ Y n) (f' : x ⟶ₒ y) :
    (h.link l).relHom (h.link m) f f' ↔ l.relHom m (fun n => (f n).rf) f'.rf := by
  change (h.link l).map (h.link m) f = f' ↔ _
  rw [← Hom.rf_injective.eq_iff, h.rf_map_link]
  exact ⟨fun h => h ▸ l.rel_map m (fun n => (f n).rf), DLink.relHom.eq⟩

theorem dlink_relHom (l : h.rf.Link X x) (m : h.rf.Link Y y)
    (f : ∀ n, X n ⟶ₒ Y n) (f' : x ⟶ₒ y) :
    l.relHom m f f' ↔ (h.dlink l).relHom (h.dlink m) (fun n => (f n).rf) f'.rf := by
  rw [← h.link_relHom, link_dlink, link_dlink]

@[simp] theorem link_relIso (l : P.DLink (fun n => (X n).rf) x.rf)
    (m : P.DLink (fun n => (Y n).rf) y.rf)
    (e : ∀ n, X n ≅ₒ Y n) (e' : x ≅ₒ y) :
    (h.link l).relIso (h.link m) e e' ↔ l.relIso m (fun n => (e n).rf) e'.rf :=
  h.link_relHom l m (fun n => (e n).hom) e'.hom

theorem dlink_relIso (l : h.rf.Link X x) (m : h.rf.Link Y y)
    (e : ∀ n, X n ≅ₒ Y n) (e' : x ≅ₒ y) :
    l.relIso m e e' ↔ (h.dlink l).relIso (h.dlink m) (fun n => (e n).rf) e'.rf :=
  h.dlink_relHom l m (fun n => (e n).hom) e'.hom

@[implicit_reducible]
def sqC (i) : Stage.Transport.Square (fun n => n)
    (fun n => rfC (V n) i) (rfC V' i) h.rf P.C where
  adm hx := ((h.droot hx).app i).obj.adm
  app _ := .refl _
  naturality hx hy f := (h.rel_map hx hy f i).obj.comm.symm

theorem compatC (l : h.rf.Link X x) (i) :
    (h.sqC i).Compat (fun n => (rfC (V n) i).root (X n)) ((rfC V' i).root x)
      l ((h.dlink l).app i).obj := by
  constructor
  simp only [AddFun.root_iso, Iso.refl_hom, P.C.map_id]
  rfl

theorem link_compatC (l : P.DLink (fun n => (X n).rf) x.rf) (i) :
    (h.sqC i).Compat (fun n => (rfC (V n) i).root (X n)) ((rfC V' i).root x)
      (h.link l) (l.app i).obj := by
  simpa using h.compatC (h.link l) i

@[implicit_reducible]
def sqG (i) : Stage.Transport.Square (fun n => n)
    (fun n => rfG (V n) i) (rfG V' i) h.rf P.G where
  adm hx := ((h.droot hx).app i).fiber.adm
  app _ := .refl _
  naturality hx hy f := (h.rel_map hx hy f i).fiber.comm.symm

theorem compatG (l : h.rf.Link X x) (i) :
    (h.sqG i).Compat (fun n => (rfG (V n) i).root (X n)) ((rfG V' i).root x)
      l ((h.dlink l).app i).fiber := by
  constructor
  simp only [AddFun.root_iso, Iso.refl_hom, P.G.map_id]
  rfl

theorem link_compatG (l : P.DLink (fun n => (X n).rf) x.rf) (i) :
    (h.sqG i).Compat (fun n => (rfG (V n) i).root (X n)) ((rfG V' i).root x)
      (h.link l) (l.app i).fiber := by
  simpa using h.compatG (h.link l) i

/-- At each vertex a cut of restriction families gives a recovering cut. -/
theorem recover (l : h.rf.Link X x) (i)
    {U : ∀ n, (X n).Cut} {U' : x.Cut} (hu : l.relCut U U') :
    ((h.dlink l).app i).Recover
      (fun n => (rfG (V n) i).cut (U n)) ((rfG V' i).cut U') where
  all _ := good_rfG_cut _ _
  rel := ((h.compatG l i).relCut hu (fun n => (rfG (V n) i).root_rel_cut _)).mp
    ((rfG V' i).root_rel_cut U')
  good := good_rfG_cut _ _
  tendsto := by
    simp only [price_rfG_cut]
    exact ((h.dlink (l.sub hu)).app i).tendsto_mass

theorem linear {K : Type*} [Semiring K] {a : ∀ n, (A n).KLin K} {b : B.KLin K}
    (hk : P.C.Linear (fun n => (a n).C.toScalars) b.C.toScalars) :
    h.rf.Linear (fun n => (a n).rf (V n)) (b.rf V') where
  rel_scalar l r := by
    rw [h.dlink_relHom]
    simp only [KLin.rf_map_rf]
    exact fun i => hk.rel_scalar ((h.dlink l).app i).obj r

end RFProps
end OAI.NumberTheory.BSD.AC.Transport
