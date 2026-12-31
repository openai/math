module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Legal

/-!
# Pages under label pulls, variable renamings, and compatible unions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator Literal OC

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

variable {L' : Type} {M M' : Osc p L}
variable (g : L' → L) (e : Equiv.Perm Var)

lemma Fits.extend {t v} (h : Fits (s := s) M t v) (hs : M.Sub M')
    (hM : M.Valid) (hM' : M'.Valid) :
    Fits M' t v :=
  ⟨h.tame, fun l i => (h.here l i).extend hs hM hM'⟩

namespace Icon

def pull : Icon N L → Icon N L'
  | @symbol _ _ x _ _ v => .symbol x (v ∘ g)
  | .bit x u => .bit x (g ⁻¹' u)

lemma agrees_pull (x l k) (r : Icon N L) :
    (r.pull g).Agrees x l k ↔ r.Agrees x (g l) (g k) := by
  cases r <;> rfl

lemma pull_stock (r : Icon N L) :
    (fun a => a.pull g) '' (r.stock : Set (Offer s p N L)) = (r.pull g).stock := by
  cases r with
  | symbol => exact pull_slate _ _
  | bit => simp [stock, pull]

lemma rename_stock (r : Icon N L) :
    (fun a => a.rename e) '' (r.stock : Set (Offer s p N L)) = r.stock := by
  cases r <;> simp [stock, slate, ← Set.range_comp, Function.comp_def]

end Icon

namespace Demand

def pull : Demand s p N L → Demand s p N L'
  | whole x v b => whole x (v ∘ g) b
  | span x Z b => span x (Z ∘ g) b

def rename : Demand s p N L → Demand s p N L
  | whole x v b => whole x (fun l i => MvPolynomial.rename e (v l i)) b
  | span x Z b => span x (fun l => MvPolynomial.rename e (Z l)) b

variable (f : Frame s) (d : Demand s p N L)

lemma pull_stock :
    (fun a => a.pull g) '' d.stock f = (d.pull g).stock f := by
  cases d with
  | whole => exact Set.image_singleton
  | span => exact pull_full ..

lemma rename_stock :
    (fun a => a.rename e) '' d.stock f = (d.rename e).stock f := by
  cases d with
  | whole => exact Set.image_singleton
  | span => exact rename_full ..

variable {d}

lemma Legit.pull (h : d.Legit M) : (d.pull g).Legit (M.pull g) := by
  cases d with
  | whole =>
    obtain ⟨t, hv⟩ := h
    exact ⟨t, fun l => hv.tame (g l), fun l i => (Osc.pull_here g).mpr (hv.here _ _)⟩
  | span =>
    obtain ⟨t, hz⟩ := h
    exact ⟨t, fun l => (Osc.pull_here g).mpr (hz _)⟩

lemma Legit.rename (h : d.Legit M) (hm : M.Valid) :
    (d.rename e).Legit (M.rename e) := by
  cases d with
  | whole =>
    obtain ⟨t, hv⟩ := h
    exact ⟨t, fun l => (hv.tame l).rename_singleton e, fun l i => (hv.here _ _).rename e hm⟩
  | span =>
    obtain ⟨t, hz⟩ := h
    exact ⟨t, fun l => (hz l).rename e hm⟩

lemma Legit.extend (h : d.Legit M) (hs : M.Sub M') (hM : M.Valid) (hM' : M'.Valid) :
    d.Legit M' := by
  cases d <;> obtain ⟨t, ht⟩ := h
  · exact ⟨t, ht.extend hs hM hM'⟩
  · exact ⟨t, fun l => (ht l).extend hs hM hM'⟩

end Demand

namespace Page

variable (f : Frame s) (P Q : Page s p N L)

def pull : Page s p N L' :=
  ⟨P.osc.pull g, P.recs.map (Icon.pull g), P.wants.map (Demand.pull g)⟩

def rename : Page s p N L :=
  ⟨P.osc.rename e, P.recs, P.wants.map (Demand.rename e)⟩

def append : Page s p N L :=
  ⟨P.osc.union Q.osc, P.recs ++ Q.recs, P.wants ++ Q.wants⟩

lemma kit_pull : (P.pull g).kit f = (P.kit f).pull g :=
  Kit.ext rfl (by
    simp [kit, pull, allStock, Set.image_union, Set.image_iUnion,
      Icon.pull_stock, Demand.pull_stock])

lemma kit_rename : (P.rename e).kit f = (P.kit f).rename e :=
  Kit.ext rfl (by
    simp [kit, rename, allStock, Set.image_union, Set.image_iUnion,
      Icon.rename_stock, Demand.rename_stock])

lemma kit_append : (P.append Q).kit f = (P.kit f).union (Q.kit f) :=
  Kit.ext rfl (by
    simp only [kit, append, allStock_append, Kit.union_stock]
    ac_rfl)

variable {P Q}

lemma Good.pull (h : P.Good) : (P.pull g).Good where
  valid :=
    (h.valid.pull g).mono (fun hr r hm =>
      (Icon.agrees_pull ..).mp (hr (r.pull g) (List.mem_map_of_mem hm)))
  legit d hd := by
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
    exact (h.legit d hd').pull g

lemma Good.rename (h : P.Good) : (P.rename e).Good where
  valid := h.valid.rename e
  legit d hd := by
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
    exact (h.legit d hd').rename e h.valid.toValid

lemma Good.append (h : P.Good) (k : Q.Good) (hc : P.osc.Compat Q.osc) :
    (P.append Q).Good := by
  have v : (P.osc.union Q.osc).Good (fun t => Agree (P.recs ++ Q.recs) (0, t)) := by
    refine Osc.Good.union (h.valid.mono ?_) (k.valid.mono ?_) hc
    · exact fun hr r hm => hr r (List.mem_append_left _ hm)
    · exact fun hr r hm => hr r (List.mem_append_right _ hm)
  refine ⟨v, fun d hd => ?_⟩
  rcases List.mem_append.mp hd with hd | hd
  · exact (h.legit d hd).extend Osc.sub_union_left h.valid.toValid v.toValid
  · exact (k.legit d hd).extend hc.sub_union_right k.valid.toValid v.toValid

end Page

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
