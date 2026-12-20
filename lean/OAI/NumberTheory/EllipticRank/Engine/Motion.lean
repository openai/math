module
public import OAI.NumberTheory.EllipticRank.Engine.Kernel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Tick

variable (d e : Tick G) (U V : H.model.Zone A)

/-- Image under tick. -/
def push : H.model.Zone A :=
  Band.byTop (H := H) (fun a => ∃ b ∈ₕ U, d.run b = a)

theorem push_zone (E : H.Ticket A) : d.push (H.zone E) = (H.zone (E.move d.mod)) :=
  Band.byTop_eq (U := H.band (E.move d.mod)) (mem_move E d)

theorem mem_push (a : H.model.Pin o A) :
    a ∈ₕ d.push U ↔ ∃ b ∈ₕ U, d.run b = a := by
  obtain ⟨E,rfl⟩ := H.rep_zone U; rw [push_zone]; exact mem_move E d a

@[legal] theorem legal_push : Legal (@push _ _ _ _ H) := by
  legal_intro I A hA d hd U hU
  obtain ⟨E,_,rfl⟩ := H.present_zone hU.asLegal
  simp only [push_zone]; legal

def ker : H.model.Zone A :=
  Band.byTop (H := H) (fun p => p ∈ₕ U ∧ d.run p = 0)

theorem ker_zone (E : H.Ticket A) : d.ker (H.zone E) = H.zone (H.kernel E d) :=
  Band.byTop_eq (U := H.band (H.kernel E d)) (d.mem_kernel E)

@[legal] theorem legal_ker : Legal (@ker _ _ _ _ H) := by
  legal_intro I A hA d hd U hU
  obtain ⟨E,_,rfl⟩ := H.present_zone hU.asLegal
  simp only [ker_zone]; legal

@[simp] theorem mem_ker (a : H.model.Pin o A) :
    a ∈ₕ d.ker U ↔ a ∈ₕ U ∧ d.run a = 0 := by
  obtain ⟨E,rfl⟩ := H.rep_zone U
  rw [ker_zone]; exact d.mem_kernel E a

theorem rank : (d.push U).dim = U.dim - (d.ker U).dim := by
  obtain ⟨E,rfl⟩ := H.rep_zone U
  rw [ker_zone,push_zone]; exact d.dim_move E

/-- Relative preimage under tick. -/
def pull : H.model.Zone A :=
  Band.byTop (H := H) (fun a => a ∈ₕ U ∧ d.run a ∈ₕ V)

private theorem pull_formula (a : H.model.Pin o A) :
    a ∈ₕ U ⊓ (V ⊔ d.ker (U ⊔ V)) ↔ a ∈ₕ U ∧ d.run a ∈ₕ d.push V := by
  rw [Zone.mem_inf,Zone.mem_sup,mem_push]
  constructor
  · rintro ⟨h,b,k,c,l,rfl⟩
    exact ⟨h,b,k,by rw [run_add,((mem_ker ..).mp l).2, add_zero]⟩
  · rintro ⟨h,b,k,e⟩
    refine ⟨h,b,k,a-b,(mem_ker ..).mpr ⟨?_,by simp [e]⟩,by abel⟩
    exact Zone.mem_sup.mpr ⟨_,h,_,V.neg_mem k,by abel⟩

theorem pull_push : d.pull U (d.push V) = U ⊓ (V ⊔ d.ker (U ⊔ V)) := by
  apply Band.byTop_eq
  exact pull_formula d U V

/-- Every zone an image; so `pull_push` suffices for all pullbacks. -/
theorem push_back (E : H.Ticket A) : d.push (H.zone (E.move d.neg_mod)) = (H.zone E) := by
  rw [push_zone,Card.back]

@[simp] theorem mem_pull (a : H.model.Pin o A) :
    a ∈ₕ d.pull U V ↔ a ∈ₕ U ∧ d.run a ∈ₕ V := by
  obtain ⟨E,rfl⟩ := H.rep_zone V
  rw [← d.push_back E,pull_push]
  exact pull_formula ..

@[legal] theorem legal_pull : Legal (@pull _ _ _ _ H) := by
  legal_intro I A hA d hd U hU V hV
  obtain ⟨E,h,e⟩ := H.present_zone hV.asLegal
  have k : V = fun i => (d i).push (H.zone ((E i).move (d i).neg_mod)) := by simp [push_back,e]
  rw [k]
  simp only [pull_push]
  legal

theorem dim_pull : (d.pull U V).dim = U.dim - (d.push U).leak V := by
  have e : d.push (d.pull U V) = d.push U ⊓ V := by
    ext; simp only [Zone.mem_inf,mem_push,mem_pull]
    constructor
    · rintro ⟨a,⟨h,k⟩,rfl⟩; exact ⟨⟨a,h,rfl⟩,k⟩
    · rintro ⟨⟨a,h,rfl⟩,k⟩; exact ⟨a,⟨h,k⟩,rfl⟩
  have k : d.ker (d.pull U V) = d.ker U := by ext; simp +contextual
  rw [Zone.leak,← e,d.rank U,d.rank (d.pull U V),k]
  abel

section Tiny
variable (tiny : G.Tiny d.val)
include tiny

theorem tiny_push : d.push U = U := by
  have z : d.ker U = ⊥ := by
    apply le_antisymm _ bot_le
    intro o a k
    exact Zone.mem_bot.mpr (d.tiny_ker_zero tiny a ((mem_ker ..).mp k).2)
  apply Zone.eq_of_le_of_dim_ge
  · intro o a k
    obtain ⟨b,h,rfl⟩ := (mem_push ..).mp k
    exact d.run_mem U h
  · simp [rank,z]

theorem tiny_run_mem (a : H.model.Pin o A) : d.run a ∈ₕ U ↔ a ∈ₕ U := by
  refine ⟨fun h => ?_,d.run_mem U⟩
  rw [← d.tiny_push U tiny,mem_push] at h
  obtain ⟨b,k,l⟩ := h
  rwa [sub_eq_zero.mp (d.tiny_ker_zero tiny (a-b) (by simp [l]))]

end Tiny

private theorem congr_le (h : G.res d.val = G.res e.val) (l : d.val ≤ e.val)
    (a : H.model.Pin o A) : d.run a ∈ₕ U ↔ e.run a ∈ₕ U := by
  let k : Tick G := ⟨e.val-d.val,sub_nonneg.mpr l,by rtrop [e.mod,d.mod]⟩
  have t : G.Tiny k.val := by
    change G.Tiny (e.val-d.val)
    rtrop [e.mod,d.mod]
  have eq : d+k=e := Subtype.ext (show d.val + (e.val-d.val) = _ by abel)
  rw [← eq,← run_run,k.tiny_run_mem U t]

section Congr
variable (h : G.res d.val = G.res e.val)
include h

/-- Zone membership depends on time only mod negligible (hence also `push` and `pull`). -/
theorem run_mem_congr (a : H.model.Pin o A) : d.run a ∈ₕ U ↔ e.run a ∈ₕ U := by
  rcases le_total d.val e.val with l|l
  · exact congr_le d e U h l a
  · exact (congr_le e d U h.symm l a).symm

theorem pull_congr : d.pull U V = e.pull U V := by
  ext; rw [mem_pull,mem_pull,d.run_mem_congr e V h]

theorem push_congr : d.push U = e.push U := by
  apply le_antisymm
  · intro o a m
    obtain ⟨b,k,rfl⟩ := (mem_push ..).mp m
    rw [d.run_mem_congr e _ h,mem_push]
    exact ⟨b,k,rfl⟩
  · intro o a m
    obtain ⟨b,k,rfl⟩ := (mem_push ..).mp m
    rw [e.run_mem_congr d _ h.symm,mem_push]
    exact ⟨b,k,rfl⟩
