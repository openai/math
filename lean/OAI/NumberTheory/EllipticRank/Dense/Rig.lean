module
public import OAI.NumberTheory.EllipticRank.Dense.Bench

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

open Classical

namespace Params
variable (z : Params)

abbrev Selector (k n : ℕˢ) :=
  (fixed (Fin 4)) ×ᵢ z.paddles ×ᵢ HFin k ×ᵢ Bench.Row n ×ᵢ z.Ports

/-- Index into synchronization test menu; `k` controls bit counts and `n` is for slot mesh. -/
abbrev Guards (k n) := z.Selector k n ×ᵢ z.Ports

instance : Nonempty z.Ports := by standardize; exact ⟨⟨0,by omega⟩⟩
instance : Nonempty z.paddles := by standardize; exact ⟨(⟨0,by omega⟩,default)⟩
instance bench_nonempty (n) : Nonempty (Bench.Row n) := by
  standardize; exact ⟨(⟨0,by omega⟩,⟨0,by omega⟩,⟨0,by omega⟩)⟩

end Params

namespace Marquee
variable {z : Plates true} {s t : Slot} {x y : ℝˢ} {m : Marquee z} {U : (z.V 1).Sub}
variable (m) (f : z.Ribbon) (k n : ℕˢ)

/-- Hypotheses for test to force synchronization. -/
structure Rig : Prop where
  pos : 0 < k
  dial : m.Dial k
  fit : f.Fit k
  big : 1 ≺ₐ[z.G.v] (n:ℝˢ)

def branchChoice (s : Slot) (tag : Hy (Fin 4)) (j : ℕˢ) :=
  if tag = std 3 ∧ z.Live s then (z.br s (f.gate j)).comp (z.ev s z.ports)
  else z.ev s z.ports

@[legal] lemma legal_branchChoice : Legal (branchChoice f) := by unfold branchChoice; legal

/-- Recipe down to a single column: 0 = paddle, 1 = notch, 2 = slot eval (if available), 3 =
slot eval with branch gate (if live). -/
def pick (tag : Hy (Fin 4)) (pad : z.paddles) (j : ℕˢ) (s : Slot) (i : z.Ports) :=
  if tag = std 0 then m.ad pad
  else if tag ≠ std 1 ∧ z.Extra s then z.voice s (branchChoice f s tag j) i
  else z.vx 1 z.ports (z.natMat (z.tinyNotch j))

def select (a : z.Selector k n) :=
  let b := isnd a
  let c := isnd b
  let d := isnd c
  m.pick f (ifst a) (ifst b) (hval (ifst c)) (Bench.chair (ifst d)) (isnd d)

@[legal] lemma legal_pick : Legal (m.pick f) := by unfold pick; legal

@[legal] lemma legal_select : Legal (m.select f k n) := by unfold select; legal

variable [Pages z]

/-- Menu of guards (unit endomorphisms). -/
def alarm (a : z.Guards k n) := m.peel (m.select f k n (ifst a)) (isnd a)

@[legal] lemma legal_alarm : Legal (m.alarm f k n) := by unfold alarm; legal

/-- Good unit cut. -/
structure Attuned (m : Marquee z) (U : (z.V 1).Sub) : Prop where
  full : m.Full U
  level : z.height U.zone = 0
  hear : ∀ s, z.Extra s → m.Tuned U s

variable {m f k n}
variable [PlusPage z]

/-- Guard theorem: the tests suffice. -/
lemma play (rig : m.Rig f k n) (level : z.height U.zone = 0)
    (preserve : ∀ a, (m.alarm f k n a).image U ≤ U) : m.Attuned U := by
  have cue (tag pad) (j : HFin k) (r : Bench.Row n) (i) :
      m.Cue U (m.pick f tag pad (hval j) (Bench.chair r) i) := by
    intro out
    simpa only [alarm,select,ifst_ipair,isnd_ipair] using preserve
      (ipair (ipair tag (ipair pad (ipair j (ipair r i)))) out)
  obtain ⟨j₀⟩ : Nonempty (HFin k) := by
    have p := rig.pos; standardize with p; exact ⟨⟨0,p⟩⟩
  let p : z.paddles := Classical.ofNonempty
  let r₀ : Bench.Row n := Classical.ofNonempty
  let i₀ : z.Ports := Classical.ofNonempty
  have inj {i j : Fin 4} (h : i ≠ j) : std i ≠ std j := by
    exact (std_injective (α := Fin 4)).ne h
  have h : m.Full U := by
    apply m.full U rig.dial
    · intro j
      have c := cue (std 1) p j r₀ i₀
      rwa [pick,ite_eq_right (inj (by decide)),ite_eq_right (fun h => h.1 rfl)] at c
    · intro pad
      have c := cue (std 0) pad j₀ r₀ i₀
      rwa [pick,ite_eq_left rfl] at c
  refine ⟨h,level,fun _ hs => tune h hs rig.big ?_⟩
  intro r hr

  have listenR : m.Hear U (Bench.chair r) := by
    apply listen hr
    intro i
    have c := cue (std 2) p j₀ r i
    rwa [pick,ite_eq_right (inj (by decide)),ite_eq_left ⟨inj (by decide),hr⟩,branchChoice,
      ite_eq_right (fun h => inj (by decide) h.1)] at c
  refine ⟨listenR,?_⟩
  intro l A cheap
  refine stable_br rig.dial.test rig.fit l h listenR ?_ cheap
  intro j hj
  obtain ⟨i,rfl⟩ : ∃ i : HFin k, hval i = j := by standardize with hj; exact ⟨⟨j,hj⟩,rfl⟩
  apply listen_br h l
  intro out
  have c := cue (std 3) p i r out
  rwa [pick,ite_eq_right (inj (by decide)),ite_eq_left ⟨inj (by decide),hr⟩,branchChoice,
    ite_eq_left ⟨rfl,l⟩] at c

omit [PlusPage z] in
lemma spread_mass : z.mass (m.spread U).zone = U.dim :=
  congrArg Sub.dim (m.reach_one U)

omit [Pages z] [PlusPage z] in
lemma Full.strut (h : m.Full U) (A) :
    (m.spread U).zone.image (m.grid.strut A) ≤ (m.spread U).zone := by
  rw [← m.hub.zone_byMap_image m.hub]
  exact Sub.zone_le.mpr (h A)

/-- Synchronization. -/
lemma Attuned.radix (a : m.Attuned U) : RadixSync m.grid m.W (m.spread U).zone where
  ht := m.height_spread U a.level
  track A := by rw [← m.table]; exact a.full.strut _
  dim_restrict wx := by rw [spread_mass,mul_comm]; exact a.full.length wx
  ev hs := (a.hear _ hs.offstage).1.ev a.full hs
  ev_extra hs x0 x1 := by
    have w := m.stage
    apply (a.hear _ hs).1.low a.full hs <;> trop [z.toParams.ports_bounds]
  br hs := (a.hear _ hs.offstage).2 hs _
  dim := by rw [← Sub.dim_zone,dim_spread,spread_mass]
  strut := a.full.strut

end Marquee
end OAI.NumberTheory.RankCircuits.Square
