module
public import OAI.NumberTheory.Langlands.BlochKato.TP.LitOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap

/-!
# Operators on completed slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}


open Studio.Fabric
variable {F e} {G H : Fabric R D} {r q : D}

namespace Studio.Fabric.Op

variable (f : F.Op G K r) (S)

/-- Operator on the cap via the restrictions to panes. -/
@[no_expose] def capMap (h : c + r ≤ d) : F.cap S K c ⟶d G.cap S K d :=
  G.capLift S K d (fun t ht =>
    ((f.cut (subset_panes S K t)).map h).comp (F.capEval S K c t ht))
    (by
      intro s t hs le x
      simp only [Hom.comp_f, LinearMap.comp_apply, cut]
      rw [f.square _ (G.covers_subset (subset_panes S K s)) (F.panesTo S K c hs le),
        F.capEval_short S K c hs le])

theorem capEval_map (h : c + r ≤ d) (t) (ht : 0 ≤ t) (x) :
    (G.capEval S K d t ht).f ((f.capMap S h).f x) =
      ((f.cut (subset_panes S K t)).map h).f ((F.capEval S K c t ht).f x) := by
  rw [capMap,capEval_lift]
  rfl

theorem capMap_slot (h : c + r ≤ d) (x) :
    (f.capMap S h).f ((F.slotCap S K c).f x) = (G.slotCap S K d).f ((f.map h).f x) := by
  ext t ht
  rw [capEval_map,F.capEval_slot,G.capEval_slot,f.cut_res_apply]

theorem capMap_pre (i : a ≤ c) (h : c + r ≤ d) (x) :
    (f.capMap S h).f ((F.capUp S K i).f x) =
      (f.capMap S ((add_le_add_left i _).trans h)).f x := by
  ext t ht
  rw [capEval_map,capEval_map,F.capEval_up,pre_apply]

theorem capMap_post (h : c + r ≤ d) (i : d ≤ b) (x) :
    (G.capUp S K i).f ((f.capMap S h).f x) =
      (f.capMap S (h.trans i)).f x := by
  ext t ht
  rw [G.capEval_up,capEval_map,capEval_map,post_apply]

@[simp] theorem capMap_zero (h : c + r ≤ d) :
    (0 : F.Op G K r).capMap S h = 0 := by
  ext x t ht
  simp [capEval_map,cut]

@[simp] theorem capMap_add (g : F.Op G K r) (h : c + r ≤ d) :
    (f+g).capMap S h = f.capMap S h + g.capMap S h := by
  ext x t ht
  simp [capEval_map,cut]

def capMapAdd (h : c + r ≤ d) : F.Op G K r →+ (F.cap S K c ⟶d G.cap S K d) :=
  ⟨⟨fun f => f.capMap S h, capMap_zero _ _⟩, fun _ _ => capMap_add ..⟩

@[simp] theorem capMapAdd_apply (h : c + r ≤ d) :
    capMapAdd S h f = f.capMap S h := rfl

@[simp] theorem capMap_pay (i : r ≤ q) (h : c + q ≤ d) :
    (f.pay i).capMap S h = f.capMap S ((add_le_add_right i _).trans h) := by
  ext x t ht
  simp [capEval_map,cut,restrict_pay]

theorem capMap_comp (g : G.Op H K q) (f : F.Op G K r) (h : a + r ≤ c) (k : c + q ≤ d) :
    (g.comp f).capMap S ((add_assoc ..).symm.le.trans ((add_le_add_left h _).trans k)) =
      (g.capMap S k).comp (f.capMap S h) := by
  ext x t ht
  simp only [Hom.comp_f, LinearMap.comp_apply,capEval_map,cut_comp]
  rw [comp_map _ _ h k]
  rfl

@[simp] theorem capMap_id (h : c + 0 ≤ d) :
    (id F K).capMap S h = F.capUp S K ((add_zero c).symm.le.trans h) := by
  ext x t ht
  simp [capEval_map, F.capEval_up, cut]

def capDiag (f : F.Op G K 0) (d) : F.cap S K d ⟶d G.cap S K d :=
  f.capMap S (add_zero d).le

theorem capEval_diag (f : F.Op G K 0) (d t) (ht : 0 ≤ t) (x) :
    (G.capEval S K d t ht).f ((f.capDiag S d).f x) =
      ((f.cut (subset_panes S K t)).diag d).f ((F.capEval S K d t ht).f x) :=
  capEval_map ..

def capDiagRing (d) : F.Op F K 0 →+* DC.End (F.cap S K d) where
  toFun f := f.capDiag S d
  map_zero' := capMap_zero _ _
  map_add' _ _ := capMap_add ..
  map_one' := by
    rw [capDiag,one_eq,capMap_id]
    exact Hom.ext_apply (F.capUp_self S K d)
  map_mul' f g := by
    rw [mul_eq,capDiag,capMap_pay,capMap_comp _ _ _ (add_zero d).le (add_zero d).le]
    rfl

@[simp] theorem capDiagRing_apply (d) (f : F.Op F K 0) :
    capDiagRing S d f = f.capDiag S d := rfl

variable {S}

theorem capMap_restrict (i : G.Covers K L)
    (u : F.CapTo S K c T L c) (v : G.CapTo S K d T L d)
    (h : c + r ≤ d) (x) :
    ((f.restrict i).capMap T h).f (u.map.f x) = v.map.f ((f.capMap S h).f x) := by
  ext t ht
  obtain ⟨s,hs,j⟩ := u.step t ht
  obtain ⟨w,hw,k⟩ := v.step t ht
  have hq : 0 ≤ max s w := le_max_of_le_left hs
  have a := (F.panesTo S K c hs (le_max_left s w)).trans j
  have b := (G.panesTo S K d hw (le_max_right s w)).trans k
  rw [capEval_map, u.eval_map hq ht a, v.eval_map hq ht b, capEval_map]
  simp only [cut,restrict_restrict]
  exact (f.square _ _ a b _ _).symm

theorem capMap_cut (S) (i : K ⊆ L) (h : c + r ≤ d) (x) :
    ((f.cut i).capMap S h).f ((F.capRes S i c).f x) = (G.capRes S i d).f ((f.capMap S h).f x) :=
  f.capMap_restrict _ (F.capResTo S i c) (G.capResTo S i d) h x

def capMapBy (S) (h : c + r ≤ d) : CapBy (f.capMap S h) where
  stage t _ := (f.cut (subset_panes S K t)).map h
  eval t ht := f.capEval_map S h t ht

end Studio.Fabric.Op

namespace Local.Lit

variable {l : Lit p F e} {m : Lit p G e}

theorem Inter.capMap {f : F.Op G K r} (hf : l.Inter m f)
    (src : F.CapSeen e S K c) (tgt : G.CapSeen e S K d)
    (h : c + r ≤ d) (z) (x) :
    (f.capMap S h).f ((l.capAct src z).f x) =
      (m.capAct tgt z).f ((f.capMap S h).f x) := by
  ext t ht
  simp only [Op.capEval_map,capAct_eval]
  apply hf

theorem Inter.capDiag {f : F.Op G K 0} (hf : l.Inter m f)
    (src : F.CapSeen e S K d) (tgt : G.CapSeen e S K d) (z) (x) :
    (f.capDiag S d).f ((l.capAct src z).f x) =
      (m.capAct tgt z).f ((f.capDiag S d).f x) :=
  hf.capMap src tgt _ z x

theorem Inter.capComm {f : F.Op F K 0} (hf : l.Inter l f)
    (src : F.CapSeen e S K d) (z) :
    Commute (f.capDiag S d) (l.capAct src z) :=
  Hom.ext_apply (hf.capDiag src src z)
