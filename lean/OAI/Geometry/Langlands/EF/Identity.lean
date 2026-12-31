module
public import OAI.Geometry.Langlands.EF.Assembly.API
import OAI.Geometry.Langlands.EF.DSLOps
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A rail identity itself is a Page tensor; thus simulation suffices for it. -/

noncomputable section
namespace OAI.Geometry.Langlands.EF

open scoped Classical
variable {s : Scale}

namespace Page

@[expose] public def rnil (s : Scale) : RString s :=
  ⟨0, fun _ => false⟩

public theorem rnil_of {x : Row s → RString s} (h : ∑ᶠ r, (x r).1.val = 0) :
    x = fun _ => rnil s := by
  let := Fintype.ofFinite (Row s)
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  funext r
  have e := h r (Finset.mem_univ _)
  obtain ⟨⟨⟨n,hn⟩, f⟩, he⟩ := (show ∃ t, x r = t from ⟨_, rfl⟩)
  rw [he] at e ⊢
  change n = 0 at e
  subst n
  exact congrArg _ (Subsingleton.elim _ _)

/-- Encode pin equalities for any disjoint pairs. -/
theorem matching {p : ℕ} (budget : ℕ) (hp : p ≤ 2^(s.h^2))
    (b : Bool ↪ Port s) {ι : Type} (e : ι ↪ Node s) (q : ι × Bool ↪ Fin p) :
    ∃ (d : Dict s) (g : Desc s), g.Valid p budget ∧ ∀ z,
      g.contract d z = iv (∀ i, z (q (i,false)) = z (q (i,true))) := by
  let tag (v : Node s) (i : Port s) : Option (Fin p) :=
    if h : ∃ j : ι × Bool, e j.1 = v ∧ b j.2 = i then some (q h.choose) else none
  have at_node (j a) : tag (e j) (b a) = some (q (j,a)) := by
    unfold tag
    split
    · rename_i h
      rw [show h.choose = (j,a) from
        Prod.ext (e.injective h.choose_spec.1) (b.injective h.choose_spec.2)]
    · rename_i h
      exact (h ⟨(j,a), rfl, rfl⟩).elim
  have off_node {v} (h : v ∉ Set.range e) (i) : tag v i = none :=
    dite_eq_right (fun ⟨j,hj⟩ => h ⟨_,hj.1⟩)
  let g : Desc s := (fun v => (0, fun i =>
    ((tag v i).isSome, false, BitVec.ofNat _ (((tag v i).map Fin.val).getD 0),
      false, 0)), fun _ => 0)
  have len (l) : g.len l = 0 := BitVec.toNat_zero
  have src (v i) : g.src p v i = (tag v i).elim .empty .pin := by
    simp only [Desc.src, g]
    cases tag v i with
    | none => rfl
    | some n =>
      have hv : (BitVec.ofNat (s.h^2) n.val).toNat = n.val :=
        (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (lt_of_lt_of_le n.isLt hp))
      simp [hv]
  let d : Dict s := ⟨fun _ _ x => iv (x (b false) = x (b true)), by
    intros; unfold iv; split <;> simp⟩
  refine ⟨d,g,⟨by simp [len], by simp [len], ?_, by simp [len]⟩, ?_⟩
  · have pin (t) (x : Node s × Port s) (h : g.src p x.1 x.2 = .pin t) :
        ∃ j : ι × Bool, q j = t ∧ (e j.1, b j.2) = x := by
      rw [src] at h
      unfold tag at h
      split at h
      · rename_i a
        exact ⟨a.choose, Source.pin.inj h, Prod.ext a.choose_spec.1 a.choose_spec.2⟩
      · cases h
    intro t x y hx hy
    obtain ⟨j,a,rfl⟩ := pin t x hx
    obtain ⟨k,b,rfl⟩ := pin t y hy
    rw [q.injective (a.trans b.symm)]
  · intro z
    have hm : g.matchLens (fun _ _ => rnil s) := by simp [Desc.matchLens, rnil, len]
    rw [Desc.contract, finsum_eq_single _ (fun _ _ => rnil s), ite_eq_left hm]
    · have mask (v i) : g.mask v i = 0 := rfl
      simp only [d, mask, add_zero, ← iv_forall]
      apply congrArg iv
      apply propext
      constructor
      · intro h i
        funext r
        have hh := h (e i) r
        simpa [src, at_node, Option.elim, Source.cord] using hh
      · intro h v r
        by_cases hx : v ∈ Set.range e
        · obtain ⟨i,rfl⟩ := hx
          simp [src, at_node, Option.elim, Source.cord, h]
        · simp [src, off_node hx]
    · intro x hx
      exact ite_eq_right (fun h => hx (funext fun l => rnil_of ((h l).trans (len l))))

end Page


namespace Assembly
open Page
variable {α β : Type} [Bits α] [Bits β] {k m : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
public theorem Kit.good_of_simulation
    (w : Kit s k α β) (l : Layout s (Rail s k × α))
    (hc : l.count ≤ 2^(s.h^2)) (hp : l.count ≤ pages s) (hd : 2 ≤ ports s)
    (sim : ∀ d : Dict s, ∃ f, TC (s.tiny 8) f ∧ ∀ g : Desc s,
      g.Valid l.count (s.e / 2^(m+8)) →
        w.Legal m (f g) ∧ ∀ z, w.eval (f g) z = l.eval d g z) :
    w.Good l m := by
  refine ⟨?_, sim⟩
  let I := Fin k × Fin (s.e/s.H) × Fin l.high
  let q : I × Bool ↪ Fin l.count := {
    toFun x := l.packet.symm (.inl ⟨(x.1.1, x.2), x.1.2.1⟩, x.1.2.2)
    inj' := by
      rintro ⟨⟨i,j,h⟩,a⟩ ⟨⟨i',j',h'⟩,a'⟩ hq
      have := l.packet.symm.injective hq
      cases this
      rfl
  }
  let e : I ↪ Node s :=
    ⟨fun x => (q (x,false)).castLE hp, fun _ _ h =>
      congrArg Prod.fst (q.injective (Fin.castLE_injective hp h))⟩
  let b : Bool ↪ Port s :=
    ⟨fun a => ⟨a.toNat, by cases a <;> simp <;> omega⟩, by
      rintro (_|_) (_|_) <;> simp⟩
  obtain ⟨d,g,v,eq⟩ := matching (s.e / 2^(m+8)) hc b e q
  obtain ⟨f,_,hf⟩ := sim d
  refine ⟨f g,(hf g v).1,fun z => ?_⟩
  rw [(hf g v).2, Layout.eval, eq]
  unfold iv
  suffices (∀ i, l.pins z (q (i,false)) = l.pins z (q (i,true))) ↔
      (∀ i x, (z x).1 (i,false) = (z x).1 (i,true)) by simp [this]
  have pin (i j h a r u) :
      l.pins z (q ((i,j,h),a)) r u =
        bits ((z (l.lane (h,r,u))).1 (i,a)) j := by
    simp only [Layout.pins, q, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply]
    rfl
  constructor
  · intro ht i x
    obtain ⟨⟨h,r,u⟩,rfl⟩ := l.lane.surjective x
    apply bits.injective
    funext j
    rw [← pin, ← pin, ht]
  · rintro hz ⟨i,j,h⟩
    funext r u
    rw [pin, pin, hz]

end Assembly
end OAI.Geometry.Langlands.EF
