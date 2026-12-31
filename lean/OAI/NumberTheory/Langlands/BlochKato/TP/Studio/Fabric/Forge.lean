module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.License
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches

/-!
# Operator synthesis by a pin equation

A probe is licensed by an equation in the completed slot; conversely one
can solve for a lattice vector via the equation. Here we use this to build
*operators into a lattice*. We also record extension of the license to caps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Fabric

open Function DC Local

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {K : Set D} {d r s t : D}

theorem Op.Matches.capMap_eq {f : F.Op G K r} {g : F.Op G K s}
    (h : f.Matches g) (S) (i : d+r ≤ t) (j : d+s ≤ t) :
    f.capMap S i = g.capMap S j := by
  ext x u hu
  rw [capEval_map, capEval_map, (h.cut _).map i j]

theorem lift_dc {X Y Z : DC R} (f : X ⟶d Z) (p : Y ⟶d Z)
    (inj : Injective p.f) (surj : ∀ x, ∃ y, p.f y = f.f x) :
    ∃ g : X ⟶d Y, ∀ x, p.f (g.f x) = f.f x := by
  choose l hl using surj
  let a : X →ₗ[R] Y := {
    toFun := l
    map_add' _ _ := inj (by rw [hl, map_add, map_add, hl, hl])
    map_smul' _ _ := inj (by rw [hl, map_smul, RingHom.id_apply, map_smul, hl]) }
  replace hl : ∀ x, p.f (a x) = f.f x := hl
  exact ⟨⟨a, fun _ => inj (by rw [← p.d_f, hl, hl, f.d_f]),
    fun _ _ => inj (by rw [← p.p_f, hl, hl, f.p_f])⟩, hl⟩

theorem Op.factor_peek (f : H.Op F K t) (p : G.Op F K s) (cost : r + s ≤ t)
    (inj : ∀ d, Injective (p.map ((add_assoc d _ _).le.trans (add_le_add_right cost d))).f)
    (surj : ∀ d (x : H.slot K d), ∃ y, (p.map ((add_assoc d _ _).le.trans
        (add_le_add_right cost d))).f y = (f.map le_rfl).f x) :
    ∃ g : H.Op G K r, (p.comp g).Matches f := by
  choose m hm using fun d => lift_dc _ _ (inj d) (surj d)
  have nat {a d} (h : a ≤ d) (x : H.slot K a) :
      (m d).f ((H.up K h).f x) =
        (G.up K (add_le_add_left h _)).f ((m a).f x) := by
    apply inj d
    rw [hm, f.pre_apply, ← f.post_apply le_rfl (add_le_add_left h t), ← hm,
      p.post_apply, p.pre_apply]
  let g : H.Op G K r := {
    map := fun i => (G.up K i).comp (m _)
    pre := fun h _ => by
      apply Hom.ext_apply; intro x
      simp only [Hom.comp_f,LinearMap.comp_apply,nat h x,up_up]
    post := fun _ _ => by
      apply Hom.ext_apply; intro x
      simp only [Hom.comp_f,LinearMap.comp_apply,up_up] }
  have e : (p.comp g).pay cost = f := by
    apply ext_min; intro d
    rw [pay_map, comp_map']
    apply Hom.ext_apply; intro x
    change (p.map _).f ((G.up K le_rfl).f ((m d).f x)) = _
    rw [up_self]; exact hm d x
  refine ⟨g, ?_⟩
  rw [← e]
  exact (.pay_right (.refl _) cost)


variable {e : ℝ →+o D} {b a : ℝ}

theorem Taut.cap_slot_of_cover (f : Taut G F e) (ha : 0 ≤ a) (i : F.Covers {e a} K)
    (z : G.slot K d) :
    (f.cap K d).f ((G.slotCap [e] K d).f z) =
      (F.slotCap [e] K d).f ((((f.op a ha).restrict i).diag d).f z) := by
  ext u hu
  rw [Taut.eval_cap, capEval_slot, capEval_slot]
  let L := panes [e] K u
  have j : F.Covers {e u} L := F.covers_subset
    (Set.singleton_subset_iff.mpr (Set.mem_insert (e u) K))
  unfold res Taut.cut Op.cut
  exact (f.naturality ha hu i j le_rfl (G.to_res (subset_panes [e] K u) d)
    (F.to_res (subset_panes [e] K u) d) z).symm

namespace Probe.Licensed

variable {P Q : Taut F F e} {p : Probe F G e b}
  (l : p.Licensed P Q)

theorem law_slot (ha : 0 ≤ a) (i : F.Covers {e a} K)
    (k : d + e b ≤ t) (z : G.slot K d) :
    (((P.op a ha).restrict i).diag t).f (((p.peekAt K).map k).f z) =
      (F.up K (l.toOK.earn k)).f ((((Q.op a ha).restrict i).diag d).f
        ((((p.dec.op a ha).restrict i).diag d).f z)) := by
  have j : F.To (panes [e] K a) t K t := by
    refine ⟨le_rfl, ?_⟩
    change F.den (insert (e a) K) t ≤ _
    rw [den_insert _ (map_nonneg e ha)]
    refine sup_le ?_ le_rfl
    simpa only [den_singleton _ (map_nonneg e ha)] using i t
  apply (F.slotCap_bij _ ha j).1
  rw [slotCap_up_step, ← Q.cap_slot_of_cover, ← Taut.cap_slot_of_cover]
  rw [← Taut.cap_slot_of_cover]
  exact l.law k z

theorem law_cap {S} (h : F.CapGuard e S K)
    (k : d + e b ≤ t) (z : G.cap S K d) :
    (P.extend h t).f (((p.peekAt K).capMap S k).f z) =
      (F.capUp S K (l.toOK.earn k)).f ((Q.extend h d).f ((p.dec.extend h d).f z)) := by
  ext u hu
  obtain ⟨a,ha,i⟩ := h u hu
  rw [P.eval_extend _ _ hu ha i, Op.capEval_map, capEval_up,
    Q.eval_extend _ _ hu ha i, p.dec.eval_extend _ _ hu ha i]
  rw [peekAt, Op.cut_cut]
  exact l.law_slot ha i _ _

/-- Forge an operator into the modified lattice at fee r. We start with a
candidate after peek, paying a little more, but only near the pin; test by
verifying a cap equation has a solution at the desired fee. -/
theorem forge (hF : F.RadReg e K) (hG : G.RadReg e K)
    (inj : ∀ d, Injective (Q.cap K d).f)
    (raw : H.Op F K t) (cost : r + e b ≤ t) (near : G.NearPin e K (t - r))
    (test : ∀ d (x : H.cap [e] K d), ∃ y,
      (P.cap K (d+t)).f ((raw.capMap [e] le_rfl).f x) =
        (F.capUp [e] K (add_le_add_right (l.toOK.earn cost) d)).f
          ((Q.cap K (d+r)).f y)) :
    ∃ g : H.Op G K r, ((p.peekAt K).comp g).Matches raw := by
  have n (d) : G.NearPin e K (d+t-(d+r)) := by simpa using near
  apply raw.factor_peek _ cost (fun d => l.toOK.peekAt_injective_of_near hG _ (n d))
  intro d x
  obtain ⟨y,h⟩ := test d ((H.slotCap [e] K d).f x)
  rw [Op.capMap_slot] at h
  have k : d+r+e b ≤ d+t := (add_assoc ..).le.trans (add_le_add_right cost d)
  obtain ⟨z,hz,_⟩ := l.solve hF hG inj k (n d) _ _ h
  exact ⟨z,hz⟩

end Probe.Licensed
end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
