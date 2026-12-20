module
public import OAI.NumberTheory.EllipticRank.Engine.Hop
public import OAI.NumberTheory.EllipticRank.Engine.ModelAPI

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

abbrev Tick (G : Scale) := {d : ℝˢ // 0 ≤ d ∧ G.Mod d}

namespace Tick

theorem nonneg (d : Tick G) : 0 ≤ d.val := d.property.1
theorem mod (d : Tick G) : G.Mod d.val := d.property.2
theorem neg_mod (d : Tick G) : G.Mod (-d.val) := by rtrop [d.mod]

instance : Zero (Tick G) := ⟨⟨0,le_rfl,by rtrop⟩⟩
instance : Add (Tick G) :=
  ⟨fun d e => ⟨d.val+e.val,add_nonneg d.nonneg e.nonneg,by rtrop [d.mod,e.mod]⟩⟩

@[simp] theorem val_zero : (0 : Tick G).val = 0 := rfl
@[simp] theorem val_add (d e : Tick G) : (d+e).val = d.val + e.val := rfl

/-- Action on points by ticking representatives. `run_pin`: works since eye test
at nonnegative offset knows eye test at zero. -/
def run (d : Tick G) (a : H.model.Pin o A) :=
  H.pin o (hop d.val ⋆ₑ (H.rep_pin a).choose)

variable (d e : Tick G) (a c : H.model.Pin o A)

theorem run_pin {x : H.Signal A} (h : H.Live o x) :
    d.run (H.pin o x) = H.pin o (hop d.val ⋆ₑ x) := by
  obtain ⟨m,k⟩ := (H.rep_pin (H.pin o x)).choose_spec
  rw [run,(m.hop d.mod).pin_eq (h.hop d.mod),← Op.act_sub]
  have z := ((m.pin_eq h).mp k).tick d.mod
  rw [Guard.tick_see,zero_add] at z
  exact z.earlier (by trop) d.nonneg

@[legal] theorem legal_run : Legal (@run _ _ _ _ H o) := by
  legal_intro I A hA d hd a ha
  obtain ⟨x,_,h,rfl⟩ := H.present_pin ha.asLegal
  simp only [fun i => (d i).run_pin (h i),plot_iff_legal]
  exact H.legal_pin (fun i => (h i).hop (d i).mod)

@[simp] theorem zero_run : (0 : Tick G).run a = a := by
  obtain ⟨x,h,rfl⟩ := H.rep_pin a; simp [run_pin _ h]

theorem run_run : e.run (d.run a) = (d+e).run a := by
  obtain ⟨x,h,rfl⟩ := H.rep_pin a; rw [d.run_pin h,e.run_pin (h.hop d.mod), run_pin _ h]
  rw [← Op.mul_act,hop_hop,val_add,add_comm d.val]

@[simp] theorem run_add : d.run (a+c) = d.run a + d.run c := by
  obtain ⟨x,h,rfl⟩ := H.rep_pin a; obtain ⟨y,k,rfl⟩ := H.rep_pin c
  rw [← h.pin_add k,d.run_pin (h.add k),d.run_pin h,d.run_pin k,
    Op.act_add,(h.hop d.mod).pin_add (k.hop d.mod)]

@[simp] theorem run_zero : d.run (0 : H.model.Pin o A) = 0 := by
  simpa using d.run_add (0 : H.model.Pin o A) 0

@[simp] theorem run_sub : d.run (a-c) = d.run a - d.run c := by
  rw [eq_sub_iff_add_eq,← run_add,sub_add_cancel]

theorem act_run (f : K.Arr A B) : H.model.act f (d.run a) = d.run (H.model.act f a) := by
  obtain ⟨x,h,rfl⟩ := H.rep_pin a
  rw [d.run_pin h,h.act_pin,d.run_pin (h.send f),(h.hop d.mod).act_pin,hop_send]

/-- A solution transports to a delayed solution. -/
theorem transport {E : H.Ticket A} {i} (w : H.Ready o i)
    (g : H.Silent o (plug i ▷ E.g)) :
    H.Plays o (hop d.val * plug i) ∧
    H.Silent o ((hop d.val * plug i) ▷ E.g) ∧
    d.run (H.pin o (plug i ⋆ₑ E.x)) = H.pin o ((hop d.val * plug i) ⋆ₑ E.x) := by
  have p : H.Plays o (hop d.val * plug i) := by
    rw [hop,post_after_plug]
    exact (w.tick d.mod).post d.mod d.nonneg
  have hh : H.Silent o (((hop d.val * plug i) ▷ E.g).shift d.val) := by
    rw [Op.mul_load]; exact g.tick d.mod
  exact ⟨p,hh.trans (.unshift (p.stable.load E.ok) d.mod d.nonneg),
    by rw [Op.mul_act,d.run_pin (w.plays.live E.good)]⟩

/-- Maps each zone into itself. -/
theorem run_mem (U : H.model.Zone A) {a : H.model.Pin o A} (h : a ∈ₕ U) :
    d.run a ∈ₕ U := by
  obtain ⟨E,rfl⟩ := H.rep_zone U
  obtain ⟨i,w,g,rfl⟩ := H.mem_zone.mp h
  obtain ⟨p,z,k⟩ := d.transport (E := E) w g
  rw [k]; exact H.plays_zone E p z
