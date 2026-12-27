module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ZoneReads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WZone.ZoneColors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WordFrame

/-!
# Detection on slices

Given a zone slot (any finite Galois level), equality is detected
by restriction to slices at positive labels. Works also after any
finite-limit-preserving functor.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory Limits P2 P3 SharedCat LegTwist WZone
open scoped Cut

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I} {x : Wrd I}
variable {D : Type*} [Category* D]
variable {L : Sh I (STw p I) (Obj S.P) ⥤ D}
variable {M : D}

namespace ZoneDetect
variable {ps : List (Cut (STw p I))}

private def On (a b : M ⟶ L.obj (S.slot x ps)) (qs : List (Cut (STw p I))) : Prop :=
  ∀ h : S.Restr ps qs, a ≫ L.map (S.res x h) = b ≫ L.map (S.res x h)

variable {a b : M ⟶ L.obj (S.slot x ps)}

private lemma On.self (e : On a b ps) : a = b := by
  simpa [S.res_self] using e (S.restr_self _)

private lemma On.res {qs rs} (e : On a b qs) (h : S.Restr ps qs) (k : S.Restr qs rs) :
    On a b rs := by
  intro _
  rw [← S.res_comp x h k,L.map_comp,← Category.assoc,e h,Category.assoc]

variable [PreservesFiniteLimits L]

private lemma on_zero {qs} (h : S.Killed qs 0) : On a b qs :=
  fun _ => ((S.isZero_slot x h).isTerminal.isTerminalObj L _).hom_ext _ _

private lemma on_pair {c d e} (h : c+d=e) (hr : QSlot.Reg (S.slot x [c]) d)
    (ec : On a b [c]) (ed : On a b [d]) : On a b [e] := by
  have hc : S.Restr [e] [c] := by
    simpa using (S.killed (List.mem_singleton_self c)).mono (le_self_add.trans h.le)
  have hd : S.Restr [e] [d] := by
    simpa using (S.killed (List.mem_singleton_self d)).mono (le_add_self.trans h.le)
  intro he
  refine QSlot.ext_pair L h hr (hc x) (hd x) ?_ ?_
  · change (_ ≫ _) ≫ L.map (S.res x hc) = (_ ≫ _) ≫ L.map (S.res x hc)
    simp only [Category.assoc, ← L.map_comp,S.res_comp]
    exact ec _
  · change (_ ≫ _) ≫ L.map (S.res x hd) = (_ ≫ _) ≫ L.map (S.res x hd)
    simp only [Category.assoc, ← L.map_comp,S.res_comp]
    exact ed _

variable {F : Level} {i j : I}

private lemma on_pin {v : Place ℚ} {q₀ : Cut Pole}
    (hq₀ : Over v q₀) (hp : S.Restr ps [STw.ordPin p i q₀])
    (hs : ∀ g, (pin i v q₀).Labels g → On a b (((pin i v q₀).slice F g).scuts p))
    (q) (hq : q ≤ q₀) :
    On a b [STw.ordPin p i q] := by
  induction q using (measure (fun r => (pinColors F v r).ncard)).wf.induction with
  | h q ih =>
    by_cases h0 : q = 0
    · rw [h0,map_zero]; exact on_zero (S.killed (List.mem_singleton_self _))
    have ho := hq₀.of_le hq
    by_cases hu : (pinColors F v q).Subsingleton
    · obtain ⟨g,hg⟩ := ho.pin_pos h0
      have hl : (pin i v q).Labels (fun _ => g) := hg
      have hle := (ho.le_piecePin fun _ hd => hu hd (hl.pinColor_mem F)).trans
        (piecePin_mono F hq)
      refine (hs _ (hl.mono (Under.pin hq))).res
        (hp.trans (S.restr_zone (slice_le F (pin i v q₀) _))) ?_
      exact S.restr_zone (@Under.pin I i v _ _ hle)
    obtain ⟨r,s,e,ha,hr,hss⟩ := splitPin hu
    refine on_pair ?_ ?_ (ih r hr (le_self_add.trans (e.le.trans hq)))
      (ih s hss (le_add_self.trans (e.le.trans hq)))
    · rw [← map_add,e]
    · exact S.reg_of_acyclic x (S.acyclic_ordPin_pair x i ha) (S.killed (List.mem_singleton_self _))

private lemma on_edge {e₀ : Cut Seam} (hne : i ≠ j) (hc : e₀.val.Compact)
    (hp : S.Restr ps [edgeCut i j e₀])
    (hs : ∀ g, (WZone.edge i j e₀).Labels g →
      On a b (((WZone.edge i j e₀).slice F g).scuts p))
    (e) (he : e ≤ e₀) :
    On a b [edgeCut i j e] := by
  let E := ((TMap.ofHom (LegTwist.pair i j)).cut :
      Cut Seam →+o Cut (STw p I))
  induction e using (measure (fun r => (edgeColors F r).ncard)).wf.induction with
  | h e ih =>
    by_cases h0 : e = 0
    · change On a b [E e]
      rw [h0,map_zero]; exact on_zero (S.killed (List.mem_singleton_self _))
    by_cases hu : (edgeColors F e).Subsingleton
    · obtain ⟨g,hg⟩ := exists_labels_edge hne h0
      have hle := (le_pieceEdge fun _ hd => hu hd (hg.edgeColor_mem F)).trans
        (pieceEdge_mono he)
      refine (hs _ (hg.mono (Under.edge he))).res
        (hp.trans (S.restr_zone (slice_le F (WZone.edge i j e₀) g))) ?_
      exact S.restr_zone (@Under.edge I i j _ _ hle)
    obtain ⟨r,s,hadd,ha,hr,hss⟩ := splitEdge hu
    have hr' : r ≤ e₀ := le_self_add.trans (hadd.le.trans he)
    have hs' : s ≤ e₀ := le_add_self.trans (hadd.le.trans he)
    refine on_pair ?_ ?_ (ih r hr hr') (ih s hss hs')
    · change E r + E s = E e
      rw [← map_add,hadd]
    · exact (S.regular_edge_pair x hne (compact_of_le hc hs') (compact_of_le hc hr')
        (Apart.symm ha)).head

end ZoneDetect

open ZoneDetect

variable (L) [PreservesFiniteLimits L] (F : Level) {z : WZone I}

lemma slice_ext (hz : z.WFAt p)
    {a b : M ⟶ L.obj (S.slot x (z.scuts p))}
    (eq : ∀ g, z.Labels g → ∀ h : S.Restr (z.scuts p) ((z.slice F g).scuts p),
      a ≫ L.map (S.res x h) = b ≫ L.map (S.res x h)) :
    a = b := by
  apply On.self
  cases z with
  | glob => exact eq 1 trivial
  | pin => exact on_pin hz.over (S.restr_self _) eq _ le_rfl
  | edge => exact on_edge hz.1 hz.2 (S.restr_self _) eq _ le_rfl

lemma slice_app_ext (hz : z.WFAt p) {t} {M : Chart I ⥤ Obj S.P}
    {a b : M ⟶ (S.slot x (z.scuts p)).obj t}
    (eq : ∀ g, z.Labels g → ∀ h : S.Restr (z.scuts p) ((z.slice F g).scuts p),
      a ≫ (S.res x h).app t = b ≫ (S.res x h).app t) :
    a = b :=
  slice_ext (S := S) (x := x) ((evaluation _ _).obj t) F hz eq

lemma slice_sat_ext (hz : z.WFAt p) {y d}
    {a b : Sat (S.slot x (z.scuts p)) (S.slot y (z.scuts p)) d}
    (eq : ∀ g, z.Labels g → ∀ h : S.Restr (z.scuts p) ((z.slice F g).scuts p),
      a.descend (h x) (h y) = b.descend (h x) (h y)) :
    a = b := by
  ext1 t t' w
  refine slice_app_ext F hz fun g hg h => ?_
  exact (((Sat.descend_eq_iff ..).mp (eq g hg h) t t' w).symm.trans (Sat.res_descend ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
