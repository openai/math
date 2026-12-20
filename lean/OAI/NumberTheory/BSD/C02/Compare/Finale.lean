module

public import OAI.NumberTheory.BSD.C02.Compare.Supply
public import OAI.NumberTheory.BSD.C02.Compare.Column
public import OAI.NumberTheory.BSD.C02.Compare.Stout
public import OAI.NumberTheory.BSD.C02.Pair.API
public import OAI.NumberTheory.BSD.C02.Extremal.API
public import OAI.NumberTheory.BSD.C02.LA.Playback
public import OAI.NumberTheory.BSD.C02.Model.Exists
public import OAI.NumberTheory.BSD.C02.Rot.Exists
public import OAI.NumberTheory.BSD.C02.Angle.Comparison
public import OAI.NumberTheory.BSD.C02.Courier.API
public import OAI.NumberTheory.BSD.C02.Chime.API

import OAI.NumberTheory.BSD.C02.Compare.Realization
import OAI.NumberTheory.BSD.C02.Compare.ArrowOps
import OAI.NumberTheory.BSD.C02.Compare.Chorus
import OAI.NumberTheory.BSD.C02.Compare.Refrain
import OAI.NumberTheory.BSD.C02.Compare.Solos

/-!
# Supply of comparisons

We assemble the album and run.

Normal form: at every dilation, a show whose unit signal
(after row identification) encodes the left script.
Album predicate: normal **and** realized (and fee sign & row growth).

* Closed by product of shows & closure of realization; includes
  column pairs built using a single rail.
* Simultaneous comparison via choir (for any stock with the angle
  comparison at these parameters). We supply the songs for
  patterns by normal form, also songs for parks.
* Also includes the staff and X rays when realized; playback
  thus supplies model recording.

This gives ComparisonAPI; common parameters, simultaneous
realization and comparison data for any finite segment.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rehearsal

open Wisp Filter Topology
open scoped RankCircuits NumberField Classical

variable {B : Bench} {A D : Row Time}

/-! ## Identity and product rails -/

section comb
variable {K L : Type} [CommSemiring K] [CommSemiring L] {X Y : Slot}

lemma comb_ext {a b : Matrix X Y K} {c d : Matrix Y X K} {f g : Y → ℝ}
    {ac ca bd db} (ab : a = b) (cd : c = d) (fg : f = g) :
    (⟨Y, a, c, ac, ca, f⟩ : Comb K X) = ⟨Y, b, d, bd, db, g⟩ := by
  subst b d g; rfl

lemma map_prod_comb (a : Comb K X) (b : Comb K Y) (f : K →+* L) :
    (a.prod b).map f = (a.map f).prod (b.map f) := by
  refine comb_ext ?_ ?_ rfl <;> exact Matrix.ext fun _ _ => map_mul f _ _

lemma map_diag (f : K →+* L) :
    (Comb.diag K X 0).map f = Comb.diag L X 0 := by
  refine comb_ext ?_ ?_ rfl <;> exact Matrix.map_one f (map_zero f) (map_one f)

lemma dual_diag : (Comb.diag K X 0).dual = Comb.diag K X 0 :=
  comb_ext Matrix.transpose_one Matrix.transpose_one (funext fun _ => neg_zero)

lemma dilate_diag (r : ℝ) : (Comb.diag K X 0).dilate r = Comb.diag K X 0 :=
  comb_ext rfl rfl (funext fun _ => mul_zero _)

end comb

namespace Rail

variable [StoutAPI]

@[implicit_reducible]
def prod (p q : Rail B) : Rail B where
  I := p.I * q.I
  slim := p.slim.prod q.slim
  comb t := (p.comb t).prod (q.comb t)
  fee := p.fee + q.fee
  cert := (StoutAPI.prod p.cert q.cert).some

lemma unit_prod (p q : Rail B) (v : B.V) (t : Time) :
    (p.prod q).unit v t = (p.unit v t).pull Prod.fst * (q.unit v t).pull Prod.snd := by
  simp only [unit, matrix, prod, map_prod_comb, column_prod]

variable (B) (X : Slot)

lemma silent_cert :
    ∃ p : Stout (B := B) (A := fun _ => X) (fun _ => Comb.diag _ X 0) 0,
      p.mag = 0 ∧ p.tally = 0 := by
  have e : (Comb.diag (𝓞 B.F) X 0) =
      ((Comb.diag ℤ X 0).map (Int.castRingHom _)).dual := by rw [map_diag, dual_diag]
  rw [e]
  exact StoutAPI.free B (.const (Comb.diag ℤ X 0))

@[implicit_reducible]
def silent : Rail B where
  I _ := X
  slim := .constant X
  comb _ := Comb.diag _ _ 0
  fee := 0
  cert := (silent_cert B X).choose

lemma silent_matrix (v t) :
    (silent B X).matrix v t = Comb.diag _ _ 0 := map_diag _

lemma silent_one (v t) : (silent B 1).unit v t = 1 := by
  rw [unit, silent_matrix, column_diag]
  exact record_unit ..

lemma silent_bill (w b J) : (silent B X).bill w b J = 0 := by
  have h : (silent B X).cert.mag = 0 ∧ (silent B X).cert.tally = 0 :=
    (silent_cert B X).choose_spec
  simp only [bill, h, Pi.zero_apply, mul_zero, add_zero]

end Rail

section
variable [Timbre]

namespace Show

@[implicit_reducible]
def byRail (r : Rail B) : Show B :=
  ⟨r, .blank B, Pad.good_blank⟩

lemma fee_byRail (r : Rail B) :
    (byRail r).fee = r.fee := by simp only [fee, byRail, Pad.fee_blank, add_zero]

lemma unit_byRail (r : Rail B) (v t) :
    ((byRail r).unit v t).pull (((Row.prodUnit r.I) t).symm) = r.unit v t := by
  simp only [unit, byRail, Pad.blank, pull_one, mul_one, pull_pull]
  exact pull_id _

variable [StoutAPI]

@[implicit_reducible]
def byPad {p : Pad B} (h : p.Good) : Show B :=
  ⟨.silent B 1, p, h⟩

lemma fee_byPad {p : Pad B} (h : p.Good) : (byPad h).fee = p.fee := zero_add _

lemma unit_byPad {p : Pad B} (h : p.Good) (v t) :
    ((byPad h).unit v t).pull (Equiv.punitProd _).symm = p.unit v t := by
  simp only [unit, byPad, Rail.silent_one, pull_one, one_mul, pull_pull]
  exact pull_id _

variable [RunFacts] [Chime.API] (s u : Show B)

@[implicit_reducible]
def prod : Show B :=
  ⟨s.rail.prod u.rail, s.pad.prod u.pad, s.good.prod u.good⟩

abbrev cross : Row.Iso (s.row * u.row) (s.prod u).row :=
  fun _ => .prodProdProdComm ..

lemma fee_prod : (s.prod u).fee = s.fee + u.fee := by
  simp only [fee, prod, Rail.prod, Pad.fee_prod]
  exact add_add_add_comm ..

lemma unit_prod (e : Row.Iso A s.row) (f : Row.Iso D u.row) (v t) :
    ((s.prod u).unit v t).pull (((e.prod f).trans (s.cross u)) t) =
      ((s.unit v t).pull (e t)).pull Prod.fst * ((u.unit v t).pull (f t)).pull Prod.snd := by
  simp only [unit, prod, Rail.unit_prod, Pad.prod, pull_mul, pull_pull]
  exact mul_mul_mul_comm ..

end Show

/-! ## Normal form -/

def NormalAt (x : Duo B A) (c z : ℝ) : Prop :=
  ∃ s : Show B, s.fee = z * c ∧ ∃ e : Row.Iso A s.row,
    ∀ v l t, Encodes (x.getLeft v l t z) ((s.unit v t).pull (e t))

def Normal (x : Duo B A) (c : ℝ) : Prop :=
  ∀ z, 0 < z → NormalAt x c z

variable {x : Duo B A} {y : Duo B D} {c d : ℝ}

namespace Normal

lemma reix (h : Normal x c) (f : Row.Iso A D) : Normal (x.reix f) c := by
  intro z hz
  obtain ⟨s,p,e,q⟩ := h z hz
  refine ⟨s,p,f.symm.trans e,fun v l t => ?_⟩
  have r := (q v l t).reix (f t)
  rw [pull_pull] at r
  exact r

lemma dilate (h : Normal x c) {r : ℝ} (hr : 0 < r) :
    Normal (x.dilate r) (r * c) := by
  intro z hz
  unfold NormalAt
  simp only [Duo.getLeft_dilate, ← mul_assoc, mul_comm z r]
  exact h _ (mul_pos hr hz)

variable [StoutAPI]

lemma prod [RunFacts] [Chime.API] (hx : Normal x c) (hy : Normal y d) :
    Normal (x.prod y) (c + d) := by
  intro z hz
  obtain ⟨s,a,e,h⟩ := hx z hz
  obtain ⟨u,b,f,g⟩ := hy z hz
  refine ⟨s.prod u, by rw [Show.fee_prod, a, b, mul_add],
    (e.prod f).trans (s.cross u), fun v l t => ?_⟩
  rw [Duo.getLeft_prod, Show.unit_prod]
  exact (h v l t).prod (g v l t)

lemma columns (b : Block B A) (h : Slim A)
    (p : Stout (B := B) (fun t => (b t).dual) c) :
    Normal (Duo.columns B b) c := by
  intro z hz
  obtain ⟨q⟩ := StoutAPI.dilate hz p
  let r : Rail B := ⟨A,h,_,_,q⟩
  refine ⟨.byRail r, Show.fee_byRail r, (Row.prodUnit r.I).symm, fun v l t => ?_⟩
  erw [Show.unit_byRail]
  simp only [Duo.getLeft, Duo.columns, Comb.dilate_spit]
  exact .column _

end Normal

lemma normalAt_pad [StoutAPI] (p : Pad B) (h : p.Good)
    (w : Duo B (fun t => p.row t.n)) {z : ℝ} (fee : p.fee = z * c)
    (enc : ∀ v l t, Encodes (w.getLeft v l t z) (p.unit v t)) :
    NormalAt w c z := by
  refine ⟨.byPad h, (Show.fee_byPad h).trans fee,
    fun _ => (Equiv.punitProd _).symm, fun v l t => ?_⟩
  erw [Show.unit_byPad h]
  exact enc v l t

lemma Normal.slim (h : Normal x c) : Slim A :=
  let ⟨s,_,e,_⟩ := h 1 one_pos
  (s.rail.slim.prod (.n s.pad.row)).of_iso e.symm

/-! ## Album -/

variable (R : Run B)

@[implicit_reducible]
def album : Album B where
  plays a b := Normal a b ∧ a.Realized R ∧ 0 ≤ b

lemma valid : (album R).Valid R := fun h => h.2.1

variable [StoutAPI]

lemma plays_columns [ColumnAPI] (b : Block B A) (h : Slim A)
    (p : Stout (B := B) (fun t => (b t).dual) c) (hc : 0 ≤ c) :
    (album R).plays (Duo.columns B b) c := by
  refine ⟨.columns b h p, ColumnAPI.realized R b ?_, hc⟩
  simpa only [Comb.dual, abs_neg] using p.scores

variable [RunFacts] [Chime.API]

lemma closed [ColumnAPI] [PairAPI] [MomentAPI] : (album R).Close where
  slim h := h.1.slim
  nonneg h := h.2.2
  reix e h := ⟨h.1.reix e, h.2.1.reix e, h.2.2⟩
  dilate hr h := ⟨h.1.dilate hr, h.2.1.dilate hr, mul_nonneg hr.le h.2.2⟩
  prod h g := ⟨h.1.prod g.1, h.2.1.prod g.2.1, add_nonneg h.2.2 g.2.2⟩
  free h := plays_columns R _ h.slim (StoutAPI.free B h).choose le_rfl
  graph h g m hb ha r b := plays_columns R _ (h.sum g)
    (StoutAPI.graph h g m hb ha r b).some (mul_nonneg hb ha)

lemma covers [CourierAPI] (hC : 0 ≤ B.C) : (album R).Covers R where
  staff a hx := ⟨fun z _ => normalAt_pad _ (Staff.good B (letter a) z)
    (Duo.staff B a) (by rw [Staff.fee, mul_zero]) (Staff.encodes B _ _), hx, le_rfl⟩
  X t b d N r _ hx := by
    refine ⟨fun z hz => ?_, hx, t.price_nonneg hC N.w_nonneg⟩
    let p : Solo B := ⟨t,N,r,b,d,z,hz⟩
    exact normalAt_pad _ p.good (Duo.X B b N) p.fee p.encodes

end

/-! ## Songs to patterns and parks -/

lemma picked {X : Slot} (p : Pick (A * fun _ => X)) (e : Row.Iso A D)
    {v : B.V} {t : Time} {x : Signal (B.K v) (A t)} {y : Signal (B.K v) (D t)}
    (h : (x.pull (e t).symm).Echo y) :
    (Tone.struck x (p.test v t)).Echo
      (Tone.struck y ((p.reix (e.prod (.refl _))).test v t)) := by
  rw [← Tone.struck_reix x (e t)]
  exact Tone.struck_echo h _

variable [Timbre]

lemma diag (s : Show B) (b : ℝ) {J : ℝ} (hJ : 0 < J) (k : ℝ) (v t) :
    (((s.unit v t).dilate (k * J ^ 5)).offset (J * (k * J ^ 5))).Echo
      (s.part none b J k k v t) := by
  refine ⟨s.rail.stipend none b J t, ?_⟩
  have a : J * (k * J ^ 5) = k * J ^ 6 := by ring
  have d : k * J ^ 6 / J = k * J ^ 5 := by field_simp
  simp only [offset, Show.unit, Rail.unit, Show.part, Rail.part, s.good.diagonal,
    dilate_mul, dilate_pull, send_mul, send_pull, pull_bonus, dilate_column, send_column,
    smul_zero, zero_add, a, H, d, bonus_mul]

variable (R : Run B) {cat : Catalog Arena2} {d : Rack cat}

lemma pattern [RunFacts] [Chime.API] (p : Pattern (album R) d) :
    ∃ x : Song B d.slot, x.Dynamic ∧ x.Plays R p := by
  obtain ⟨s,a,e,h⟩ := p.plays.1 1 one_pos
  rw [one_mul] at a
  simp only [Duo.getLeft, Spray.dilate_one] at h
  let m := Pick.of p.neat
  let q := m.reix (e.prod (.refl _))
  refine ⟨s.song none q, s.dynamic none q, Song.plays_of R _ p
    (a ▸ s.tends_bill q) _ h ?_⟩
  intro J k hJ _ v _ t
  refine picked m e (y := s.part none q.size J k k v t) ?_
  rw [offset, dilate_pull, send_pull, pull_pull, Equiv.self_comp_symm, pull_id]
  exact diag s _ hJ k v t

variable [StoutAPI]

lemma silent (X : Slot) (r : Gear) (b J k : ℝ) (v : B.V) (t) :
    ((record (B.K v) (wall r) X).pull Prod.fst).Echo
      ((Show.byRail (Rail.silent B X)).part (some r) b J k k v t) := by
  refine ⟨(Rail.silent B X).stipend (some r) b J t, ?_⟩
  simp only [Show.byRail, Show.part, Pad.blank, pull_one, mul_one, Rail.part, H,
    Rail.silent_matrix, dilate_diag, column_diag, pull_bonus]
  rfl

variable [RunFacts] [Chime.API]

lemma park (p : Park d) :
    ∃ x : Song B d.slot, x.Dynamic ∧ x.Parks R p := by
  let s := Show.byRail (Rail.silent B p.row)
  let r : Gear := ⟨p.H,p.pos⟩
  let e : Row.Iso (fun _ => p.row) s.row := (Row.prodUnit _).symm
  let m : Pick ((fun _ => p.row) * fun _ => d.slot) := Pick.of (.const p.comb)
  let q := m.reix (e.prod (.refl _))
  refine ⟨s.song (some r) q, s.dynamic (some r) q, Song.parks_of R _ p ?_ ?_⟩
  · funext J
    simp only [Show.song, s, Show.byRail, Pad.fee_blank, Rail.silent_bill,
      mul_zero, add_zero, Pi.zero_apply]
  · intro J k _ _ v _ t
    exact picked m e (silent p.row r q.size J k v t)

/-! ## Supply -/

variable [Angle.Comparison]

lemma comparison (S : Stock B) (comp : Angle.Compares B.C B.grid) :
    Nonempty ((album S.run).Comp S.run) :=
  (choir S comp).album _ (valid S.run) (pattern S.run) (park S.run)

variable [ColumnAPI] [PairAPI] [MomentAPI] [CourierAPI] [Convert]
         [Rot.InvariantPF] [Playback]

lemma deliver (comp : Angle.Compares B.C B.grid) (hC : 0 ≤ B.C)
    (a : ∀ v : B.F.Pl, Tower v) :
    ∃ (R : Run B) (P : Album B) (cold : Basecoat),
      R.Tuned cold.base ∧ P.Close ∧ P.Valid R ∧ Nonempty (P.Comp R) ∧
      Nonempty (Recording R P (diorama B.size a) (goals B.C B.size a)) := by
  obtain ⟨pf⟩ := Rot.InvariantPF.exists_pf B.F
  obtain ⟨S,_⟩ := Stock.exists_pf (B := B) pf
  obtain ⟨cold,h⟩ := S.tuned
  exact ⟨S.run, album S.run, cold, h, closed S.run, valid S.run, comparison S comp,
    Playback.recording B S.run S.honest a _ (covers S.run hC)⟩

public theorem finale [TowerExists] : ComparisonAPI where
  supply := by
    obtain ⟨C,hC,g,h⟩ := Angle.Comparison.comparison
    have hpos := lt_of_lt_of_le one_pos hC
    refine ⟨C,hpos,fun F s => ?_⟩
    let a (v : F.Pl) := (TowerExists.tower v).some
    exact ⟨a,fun p => ⟨g,deliver (B := Bench.segment F p s g C) h hpos.le a⟩⟩

end OAI.NumberTheory.BSD.C02.Rehearsal
