module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Ten
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Jet
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Shorten

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
open Sheet OAI.NumberTheory.ShaFiniteness Mix Translation Terrain OAI.NumberTheory.HeckeWeil.AR
open Finset (univ)

variable {W : Coh} {p : Param} {E : Curve}

/-- The sectors from an Hz (at width A). -/
def sectors (p : Param) (E : Curve) (H : Hz W p E.dyadic) : Sector W (Labels E p) where
  E := H.E
  part r := H.rect (E.stageSites p r) (capD p (A p))

variable [W.Coords]

/-- The literal tensor system, before consulting any Mix. -/
def pure (W : Coh) [W.Coords] (p : Param) (E : Curve) (t : Fin p.d → ℝ) (w : ℝ) :
    Hz W p E.dyadic where
  E := univ.ten fun i => W.unary (t i) w
  rect g x := univ.ten fun i =>
    (W.η.ob (W.unary (t i) w)).perp (W.jet E (t i) w (g i) (x i))

variable (W p E) (t : Fin p.d → ℝ) [BackAPI] {w : ℝ}

theorem pure_good (hw : 0 < w) : (pure W p E t w).Good where
  reg := Coh.HostTen.register (fun _ _ => unaryRegister _ _ hw)
  le g x := by
    dsimp only [pure]
    rw [Coh.HostTen.obj]
    exact Cut.ten_le_full fun _ _ => Ob.perp_le ..

variable [JetLaw]

theorem pure_sectors [Coh.BackLocal] {pr : Nat.Primes} (hp : E.Good pr) :
    (sectors p E (pure W p E t (A p))).Even ∧
    (sectors p E (pure W p E t (A p))).Here (W.place pr) := by
  let P : E.grid p.D → E.Point KB := Subtype.val
  let Z i := jetSector W E (t i) (A p) P
  have ev i : (Z i).Even := jetSector_even _ _ _ (A_pos p) Subtype.val_injective
  have eq : sectors p E (pure W p E t (A p)) = Sector.ten Z := by
    dsimp only [pure, sectors, Sector.ten, Z, jetSector]
    rw [E.card_grid, Nat.cast_pow]
    rfl
  rw [eq]
  exact ⟨Sector.even_ten ev, Sector.here_ten ev (W.extended pr) fun _ =>
    jetSector_here _ _ _ (A_pos p) Subtype.val_injective (fun r => (E.stageLabel p r).property) hp⟩

theorem pure_rect_eq_bot (g x) (hx : ¬ ∀ i, 0 < x i) :
    (pure W p E t w).rect g x = ⊥ := by
  obtain ⟨i, hi⟩ := not_forall.mp hx
  dsimp only [pure]
  rw [← Cut.len_eq_zero,
    Cut.len_ten_cells (X := fun j => W.H (W.unary (t j) w)) (fun _ _ => Ob.perp_le ..)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [W.jet_full _ _ _ _ (not_lt.mp hi), Ob.perp_full, Cut.len_bot])

variable {W p E}

theorem pure_lit [Coh.Affordable.API] {L : Lodge W (Labels E p)} {v : W.Place}
    (hn : Noon E p L) (lg : L.Good v) (hw : w ∈ Set.Icc (A p) (2 * A p)) :
    let H := pure W p E t w
    let bundle := L.pkt * L.sep * H.E
    ∃ Y : W.G.Back.Cut, len Y ≤ W.r bundle * (L.theta + 1 / p.L ^ 5) ∧
      ∀ r x, ∑ i, x i ≤ gate p →
        W.Affordable bundle 3 (L.K r * H.rect (E.stageSites p r) x) ∧
        L.K r * H.rect (E.stageSites p r) x ≤ Y := by
  dsimp only
  obtain ⟨Y, l, h⟩ := hn.lit t hw
  refine ⟨Y, l, fun r x hsum => ?_⟩
  by_cases hx : ∀ i, 0 < x i
  · exact h r x hx hsum
  rw [pure_rect_eq_bot _ _ _ _ _ _ hx, Cut.mul_bot_cut]
  have g := pure_good W p E t ((A_pos p).trans_le hw.1)
  exact ⟨Coh.Affordable.bot (((lg.pkt.mul lg.sep).mul g.reg).bundle) _, bot_le⟩

variable (W p E)

omit [JetLaw] in
theorem pure_shift [Coh.JetShortenAPI] (rw' : RatReal w) (hw : 0 < w)
    (g : Sites p E.dyadic) :
    let H := pure W p E t w
    ∃ f : W.G.Back.Arr, (f :ₒ W.H H.E ⟶ W.H H.E) ∧ f.Iso ∧
      ∀ s x, f.map (H.rect s x) = H.rect (g+s) x := by
  dsimp only [pure]
  rw [Coh.HostTen.obj]
  let X i := W.η.ob (W.unary (t i) w)
  have this (i) : ∃ f : W.G.Back.Arr, (f :ₒ (X i).back ⟶ (X i).back) ∧ f.Iso ∧
      ∀ (s : E.dyadic) x, f.map ((X i).perp (W.jet E (t i) w s x)) =
        (X i).perp (W.jet E (t i) w (g i + s : E.dyadic) x) := by
    obtain ⟨j,on,iso,shift⟩ := W.jet_signed E (t i) (t i) (g i) rw' hw (.inl rfl)
    have o : W.η.arr j :ₒ X i ⟶ X i := by unfold X; wt
    have is : (W.η.arr j).back.Iso := (Arr.iso_back _).mpr (W.η.iso_arrT iso)
    exact ⟨_, by wt, is.inv, fun s x => by
      rw [is.map_inv, ← o.perp_map, shift, one_smul]⟩
  choose j o iso shift using this
  refine ⟨_, Arr.ten_on (fun i _ => o i), Arr.iso_ten (fun i _ => iso i), fun s x => ?_⟩
  rw [Arr.map_ten]
  · exact Finset.ten_congr' fun i _ => shift i _ _
  · intro i _
    rw [(o i).src]
    exact Ob.perp_le ..

end OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf
