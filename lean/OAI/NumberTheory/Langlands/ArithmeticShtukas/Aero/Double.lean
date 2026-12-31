module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Matin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Sunlamp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Airwave
public import OAI.NumberTheory.Langlands.WindroseStep
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Warm
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Singer

/-!
# Combining earned readiness and tuned stations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission Pair Illum
open PIT Cuisine Tide Anchor
open UV Origin

set_option backward.isDefEq.lazyProjDelta false

variable {d : ℕ}
variable [Serre.Available.{0}] {f : Starlight}
variable {q p : Pole g K} {b : Spark g}
variable {v : BoothEra g K f} {i : v.Seat}
variable {ℓ : Nat.Primes} {l : g.setup.Scope ℓ} {k : g.setup.QuakeShape}

local notation "P" => Plaque g.setup
local notation "U" => mainU
local notation "I" => MainIdx
local notation "Y" => f.years I
local notation "τ" => pairOf b
local notation "O" => v.O b i


section

open _root_.Filter
omit [Serre.Available]

theorem sizeWhite (p : Plate d 0) (G : Face) {n : ℕ} (hn : 0 < n) (i) :
    G.White (G.extend (p.size G n i)) := by
  refine ⟨G.supports_extend _, G.extend_nonneg (fun _ => (p.stopco_pos hn i).le), ?_⟩
  intro _ h
  obtain ⟨⟨r,s⟩,mem,rfl⟩ := Finset.mem_image.mp h
  refine ⟨s, ?_⟩
  exact (p.stopco_pos hn i).trans_eq (G.extend_val (p.size G n i) ⟨_,mem⟩).symm

def rail (p : Plate d 0) (t : Stereo.Twin) (n : ℕ) : Spectrum p :=
  ⟨fun i => t.fx.extend (p.size t.fx n i),
    fun j => t.fy.extend (p.size t.fy n j)⟩

lemma rail_wide (p : Plate d 0) {t : Stereo.Twin} {σ : Strait t}
    (h : σ.Sound) :
    ∀ᶠ n in atTop, (rail p t n).Wide σ := by
  obtain ⟨k,hk⟩ := exists_nat_gt σ.bound
  filter_upwards [p.eventually_wishes (k : ℚ)] with n wn
  have b (G : Face) (c) (mem : c ∈ G) (i) : σ.bound < G.extend (p.size G n i) c := by
    rw [G.extend_apply,dite_eq_left mem]
    exact hk.trans_le (by exact_mod_cast wn.2 i)
  exact ⟨fun i => ⟨sizeWhite _ _ wn.1 _, b _ _ h.left i⟩,
    fun j => ⟨sizeWhite _ _ wn.1 _, b _ _ h.right j⟩⟩

end

/-- A dish uses bare annual notes as voice. -/
structure Dish (v : BoothEra g K f) (b : Spark g) (i : v.Seat) (J : Type) where
  out : J → (v.O b i).C.ac
  listens : ∀ j, Mor (v.O b i).seed (out j)

abbrev Dish.mic {J} (u : Dish v b i J) : Mic v b i J :=
  ⟨_,Arch.chant Y U v.c b.face i.data,u.out,u.listens⟩

/-- Annual rights at a pad. -/
structure Airplay (o : Origin l k) (σ : Strait τ) (B : Blueprint l)
    (m : Odometer g.setup) (depth : ℕ)
    (u : Dish v b i (Pose l)) (r : Recipe U (Years.lamp Y i.data) P) : Prop where
  estate : Hold.Estate Y U i.data b.face b.twin.face (τ).face
  fee : Recipe.Good (i.data.station U (τ).face) r σ.Wide m.fee
  wires : ∃ p : StripPair l U (Years.lamp Y i.data),
    Airs o σ B m depth p r ∧ Mast.Catches o σ.left.Wide p.x u.listens

variable [DG.Db.Law] {blade : Plate d 0}

/-- Tune an annual sale to amplitude at bounded quote. -/
def Bid (v : BoothEra g K f) (b : Spark g)
    (s : Spectrum blade) (Ω : P) (h : ℚ) (n : ℕ) (max signal : ℝ)
    (fee : Qty → P → ℝ)
    (i : v.Seat) (r : Recipe U (Years.lamp Y i.data) P) (χ : (v.O b i).C → ℂ) : Prop :=
  IsCharge χ ∧
  ∃ (e : Spool f U)
    (x : Mast e i.data b.face v.c blade)
    (y : Mast e i.data b.twin.face v.c blade),
    x.At s.x ∧ y.At s.y ∧ x.α.price = venueFare i b h n ∧
    ∃ bank ψ, Tune bank (x.sale y r fee) x.α y.α χ ψ Ω max signal

theorem Airplay.cue [Rollout.Tools]
    {l : g.setup.Scope q.d.p}
    {o : Origin l k} {σ : Strait τ} {B : Blueprint l}
    {m : Odometer g.setup} {depth : ℕ}
    {u : Dish v b i (Pose l)} {r : Recipe U (Years.lamp Y i.data) P}
    {s : Spectrum blade} {Ω : P} {h : ℚ} {n : ℕ} {max signal : ℝ}
    {χ : (O).C → ℂ}
    (air : Airplay o σ B m depth u r)
    (wide : s.Wide σ)
    (ex : Spool f U → Exposure τ U i.data)
    (bid : Bid v b s Ω h n max signal m.fee i r χ) :
    Cued (q := q) o σ B m s Ω h n max signal depth u.mic χ := by
  obtain ⟨ch,e,x,y,wx,wy,price,k⟩ := bid
  have ff := full air.estate wide wx wy
  obtain ⟨p,w,bears⟩ := air.wires
  exact ⟨ch,e,x,y,x.speaks,price,ff,p,r,w,wx.clear wide.x bears,
    _,sync (ex e) ff wide air.fee,k⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
