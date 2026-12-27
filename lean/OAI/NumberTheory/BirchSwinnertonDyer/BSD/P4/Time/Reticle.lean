module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Shoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot

/-!
# Reading from any marking

For the nesting comparison we need to see two approximants, made
at different precisions, in *one* slot. And their readings on the
two parts beside the coarse gap must then be definite.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open scoped Cut

variable {C : Context} {W V : WX C}
variable (e : Crossing W) (w : W.α → Wrd W.I)

abbrev Crossing.scroll := Γ (e.tray w).slot

/-- Read some cells via marking at b. -/
def Reticle {d b : W.T} (t : Tile) (s : Set t.Cell) (F : (e.scroll w).obj d ⟶ (e.scroll w).obj b) :=
  ∃ (i : d ⟶ b) (a : Marker W.b.u),
    let m := e.markG w (.clear _) a
    ∃ j, (Γmap m).app b ≫ j = 𝟙 _ ∧
      F = (e.scroll w).map i ≫ (Γmap m).app b ≫
        (Γmap (flame (e.trayAt w a).slot e.x e.y t s)).app b ≫ j

namespace Reticle

variable {e w} (hw : W.Valid w) {t : Tile} {s : Set t.Cell}
    {d b c : W.T}
variable {g l r : Cut W.S} {f : Cut W.P} {F : (e.scroll w).obj d ⟶ (e.scroll w).obj c}
    {K : Obj W.vp}
include hw

/-- Value after any increase of the payment. -/
lemma value (h : Reticle e w t s F) (key : Shows e t s g l r f)
    (α : d ⟶ b) (β : b ⟶ c) (x : K ⟶ (e.scroll w).obj d)
    {y z : K ⟶ (e.scroll w).obj b}
    (hy : Behind _ (e.seamCut l + e.seamCut g) y)
    (hz : Behind _ (e.seamCut r + e.seamCut g) z)
    (eq : x ≫ (e.scroll w).map α = y + z) :
    x ≫ F = z ≫ (e.scroll w).map β := by
  obtain ⟨i,a,j,k,rfl⟩ := h
  rw [Subsingleton.elim i (α ≫ β), ← Category.assoc (NatTrans.app ..),
    ← Category.assoc ((e.scroll w).map _), ← Category.assoc,
    (e.lamp hw a).value key α β hy hz eq, Category.assoc,Category.assoc,k,Category.comp_id]

/-- At the twist `b` paying for the given subdivision, the
image of x (behind the gap) already splits into parts;
this makes the two readings agree, even though the
second one lands at a possibly much higher twist. -/
lemma agree (key : Shows e t s g l r f)
    (pay : d + e.pay f ≤ b) {F₀ : (e.scroll w).obj d ⟶ (e.scroll w).obj b}
    (h₀ : Reticle e w t s F₀)
    {t' s'} (key' : Shows e t' s' g l r f)
    (h : Reticle e w t' s' F) (β : b ⟶ c)
    (x : K ⟶ (e.scroll w).obj d) (hx : Behind _ (e.seamCut g) x) :
    x ≫ (F₀ ≫ (e.scroll w).map β - F) = 0 := by
  let α := h₀.choose
  obtain ⟨_,_,hl,hr,H⟩ := key.clutch.fork hw x hx α pay
  rw [Preadditive.comp_sub, sub_eq_zero, ← Category.assoc,
    h₀.value hw key α (𝟙 b) _ hl hr H, h.value hw key' α β _ hl hr H,
    (e.scroll w).map_id,Category.comp_id]

/-! ### Transfer through transactions -/
section
variable (u : W.Step V) {v : V.α → Wrd V.I} (hv : V.Valid v)
include hv

private lemma through
    (G : Txn (u.obsG (.clear _)) u.tm (e.tray w).slot ((e.step u).tray v).slot)
    (a : Marker W.b.u) :
    let b := a.reindex u.r u.linLe.lin
    let Y := (e.trayAt w a).slot
    let Z := ((e.step u).trayAt v b).slot
    ∃ D, G.NatRel D (e.markG w (.clear _) a) ((e.step u).markG v (.clear _) b) ∧
      D.NatRel D (flame Y e.x e.y t s) (flame Z (u.e e.x) (u.e e.y) t s) := by
  intro b Y Z
  obtain ⟨D,hD⟩ : ∃ D, G.NatRel D (e.markG w (.clear _) a) ((e.step u).markG v (.clear _) b) :=
    G.descends u.rays (e.blank hw).pm.toIsWeak ((e.step u).blank hv).pm.toIsWeak
      (e.blank hw).pm.conc_high
      (QSlot.regular_singleton.mpr (e.blank_at hw a).head)
      (QSlot.regular_singleton.mpr ((e.step u).blank_at hv b).head)
      (fun q => by rw [List.map_singleton,a.tm]; rfl)
  have p := e.gleam hw a
  have q := (e.step u).gleam hv b
  have x := p.pal.crt.txn q.pal.crt p.xmark q.xmark (u.sync _) D
  have y := p.pal.crt.txn q.pal.crt p.ymark q.ymark (u.sync _) D
  refine ⟨D,hD,fun d => ?_⟩
  classical
  unfold flame
  generalize Finset.filter (· ∈ s) Finset.univ = A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert c A hc ih =>
    simp [hc,ih]
    rw [x,(y _).comm_assoc]
    rfl

lemma txn {e' : Crossing V} (he : e.step u = e')
    (G : Txn (u.obsG (.clear _)) u.tm (e.tray w).slot (e'.tray v).slot)
    (h : Reticle e w t s F) :
    ∃ F' : (e'.scroll v).obj (u.tm d) ⟶ (e'.scroll v).obj (u.tm c),
      Reticle e' v t s F' ∧
      (u.obsG (.clear _)).map F ≫ (G.app c).hom = (G.app d).hom ≫ F' := by
  subst e'
  obtain ⟨i,a,j,ret,rfl⟩ := h
  obtain ⟨D,mark,cell⟩ := through (t:=t) (s:=s) hw u hv G a
  refine ⟨_, ⟨homOfLE (u.tm.monotone i.le), _, (D.app c).inv ≫
    (u.obsG (.clear _)).map j ≫ (G.app c).hom, ?_, rfl⟩,?_⟩
  · rw [← cancel_epi (G.app c).hom, ← mark.comm_assoc, Iso.hom_inv_id_assoc,
      ← Functor.map_comp_assoc,ret,CategoryTheory.Functor.map_id,
      Category.id_comp,Category.comp_id]
  · simp only [Functor.map_comp_assoc]
    rw [← G.naturality_assoc i.le,← mark.comm_assoc]
    erw [← cell.comm_assoc c,Iso.hom_inv_id_assoc]
    rfl

end

end Reticle

structure Slide where
  tile : Tile
  s : Set tile.Cell

namespace Slide

def lit (g : Ticks) (r : ℝ) : Slide := ⟨g.two r,(g.two r).lit⟩

structure Fits (a : Slide) (p : Seam) (g : Ticks) (z : Set ℤ) (r : ℝ) : Prop where
  g : a.tile.g = g
  r : a.tile.r = r
  flash : a.tile.Flash p z a.s

lemma fits_lit (g : Ticks) (r : ℝ) (p : Seam) :
    (lit g r).Fits p g {n | Odd n} r :=
  ⟨rfl,rfl,g.lit_flash r p⟩

lemma fits (p : Seam) (hc : p.Compact) (g : Ticks) (z : Set ℤ) (r : ℝ) :
    ∃ a : Slide, a.Fits p g z r := by
  have h : Printed g p g.bin := fun _ _ _ _ => id
  obtain ⟨a,rfl,rfl,u,k⟩ := h.read hc r
  refine ⟨⟨a,u ⁻¹' z⟩,rfl,rfl,fun x y m b => ?_⟩
  exact Set.mem_preimage.trans (by rw [k _ _ m b])

lemma Fits.mem {p g z r} {a : Slide} (h : a.Fits p g z r)
    {x y} (m : x-y ∈ p.times) (s : g.Safe r (x-y)) :
    a.tile.cell x y ∈ a.s ↔ g.bin (x-y) ∈ z := by
  obtain ⟨rfl,rfl,w⟩ := h
  exact w _ _ m (a.tile.mem_bright s)

end Slide

/-- Reading seen at one index. -/
def Image {d c : W.T} (g : Ticks) (z : Set ℤ) (N : ℝ) {i} {A B : Dress C}
    (r : ((e.tray w).box d).Sees i A) (n : ((e.tray w).box c).Sees i B)
    (H : A.raw ⟶ B.raw) :=
  ∃ a : Slide, a.Fits (e.p i) g z N ∧ ∃ F, Reticle e w a.tile a.s F ∧ r.send n F = H

variable {e w} {g : Ticks} {z : Set ℤ} {N : ℝ}
    {d c : W.T}

open Skip in
lemma Image.step (u : W.Step V) {v : V.α → Wrd V.I} {e' : Crossing V}
    (hw : W.Valid w) (hv : V.Valid v) (hv' : u.word w = v) (he : e.step u = e')
    {d' c'} (hd : u.tm d = d') (hc : u.tm c = c')
    {A B : Dress C} {i} {H}
    {r : ((e.tray w).box d).Sees (u.r i) A} {n : ((e.tray w).box c).Sees (u.r i) B}
    (r' : ((e'.tray v).box d').Sees i A) (n' : ((e'.tray v).box c').Sees i B)
    (h : Image e w g z N r n H) : Image e' v g z N r' n' H := by
  subst d' c'
  obtain ⟨_,fit,F,h,rfl⟩ := h
  have k := he ▸ (e.match_tray u hv')
  let G := u.slotTxnG r.blank r'.blank k
  obtain ⟨F',z,l⟩ := h.txn hw u hv he G
  have ip : e'.p i = e.p (u.r i) := he ▸ rfl
  exact ⟨_,ip.symm ▸ fit,_,z,(r.send_step u n r' n' ⟨k,rfl⟩ ⟨k,rfl⟩ (by
    change here F ≫ₛ G.skip rfl = G.skip rfl ≫ₛ here F'
    rwa [Txn.skip_rfl,Txn.skip_rfl,square_iff])).symm⟩

lemma Ticks.Safe.finer {g : Ticks} {p q x : ℝ} (h : g.Safe p x) (k : |p| ≤ |q|) :
    g.Safe q x := by
  have le : g.d q ≤ g.d p := by
    have := g.pos
    unfold d
    gcongr
  exact g.clear_mono le h

/-- The finer tile is definite on the very same parts. -/
lemma Shows.finer {i : W.α} {g : Ticks} {p q : ℝ} {v l r f}
    (slice : Slice e i g p v) (k : |p| ≤ |q|)
    {a₁ a₂ : Slide} {z}
    (hp : a₁.Fits (e.p i) g z p) (hq : a₂.Fits (e.p i) g z q)
    (h : Shows e a₁.tile a₁.s v l r f) :
    Shows e a₂.tile a₂.s v l r f := by
  have eq : l.val + r.val = e.p - v.val :=
    eq_sub_iff_add_eq.mpr (congrArg Subtype.val h.clutch.sum)
  have same (a : Cut W.S) (le : a.val ≤ l.val + r.val)
      (j : W.α) (x y) (m : x-y ∈ (a.val j).times) :
      a₁.tile.cell x y ∈ a₁.s ↔ a₂.tile.cell x y ∈ a₂.s := by
    rw [eq] at le
    have t : x-y ∈ (e.p j - v.val j).times := by
      obtain ⟨c,t⟩ := m
      exact ⟨c,t.trans_le (le j _)⟩
    by_cases z : j = i
    · rw [z] at t
      have s := slice.ok.safe t
      have u := Seam.times_sub slice.ok.nonneg t
      rw [hp.mem u s,hq.mem u (s.finer k)]
    rw [slice.off j z,sub_self,Seam.times_zero] at t
    cases t
  exact ⟨h.clutch,
    fun j x y o m => h.on j x y (fun b => o ((same l
      (le_add_of_nonneg_right r.2) j x y m).mp b)) m,
    fun j x y o m => h.off j x y
      ((same r (le_add_of_nonneg_left l.2) j x y m).mpr o) m⟩

lemma Slice.shows {g : W.α → Ticks} {N} {i v f z} {a : Slide}
    (slice : Slice e i (g i) (N i) v) (pay : e.Ticket f g N)
    (h : a.Fits (e.p i) (g i) z (N i)) :
    ∃ l r, Shows e a.tile a.s v l r f ∧ Side e i l ((g i).bin ⁻¹' z) ∧
      Side e i r ((g i).bin ⁻¹' z)ᶜ := by
  obtain ⟨_,le,k⟩ := pay i
  rw [← h.g, ← h.r] at slice k
  rw [← h.g]
  exact slice.flash h.flash le (k.any _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
