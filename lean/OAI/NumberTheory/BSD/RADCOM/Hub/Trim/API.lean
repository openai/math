module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Comp
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong
open Sheet Filter Topology

variable {Z W V : Coh}

section
variable [Z.Strict] [W.Strict] [V.Strict]

lemma CompEq.eq {G : Strong W V} {F : Strong Z W} {H : Strong Z V}
    (h : G.CompEq F H) : G.comp F = H :=
  ext h.c_arr h.g_arr

lemma compEq (G : Strong W V) (F : Strong Z W) : G.CompEq F (G.comp F) := by
  constructor <;> intro <;> rfl

lemma compEq_iff {G : Strong W V} {F : Strong Z W} {H : Strong Z V} :
    G.CompEq F H ↔ G.comp F = H :=
  ⟨CompEq.eq, fun h => h ▸ compEq ..⟩

end

variable [Z.Core] [W.Core] [V.Core] [Z.Dense] [Z.Trimmed] [W.Dense] [W.Trimmed]

instance trim_id (W : Coh) [W.Core] [W.Dense] [W.Trimmed] : (id W).Trim where
  equiv := inferInstanceAs W.C.idMap.IsEquiv
  surj := fun A => ⟨A,rfl⟩
  liftCut _ h := ⟨_,h.le,rfl⟩
  liftIso h i := ⟨_,h,i,rfl⟩

instance trim_comp (G : Strong W V) (F : Strong Z W) [F.Trim] [G.Trim] :
    (G.comp F).Trim where
  equiv := inferInstanceAs (G.c.comp F.c).IsEquiv
  surj := (Trim.surj (F := G)).comp (Trim.surj (F := F))
  liftCut a x := by
    obtain ⟨Y, y, rfl⟩ := Trim.liftCut (F := G) (F.bundle a) x
    obtain ⟨U, u, rfl⟩ := Trim.liftCut (F := F) a (Dense.visible ⟨F.bundle a, y⟩)
    exact ⟨_, u, rfl⟩
  liftIso h i := by
    obtain ⟨g, hg, ig, rfl⟩ := Trim.liftIso (F := G) ((h).trans (G.comp_g_ob F _)) i
    obtain ⟨p, hp, ip, rfl⟩ := Trim.liftIso (F := F) hg ig
    exact ⟨_, hp, ip, rfl⟩

variable (F : Strong W V) [F.Trim]

include F

lemma liftBundle {B} (b : V.Bundle B) :
    ∃ A, W.Bundle A ∧ F.c.ob A = B := by
  obtain ⟨A, rfl⟩ := Trim.surj (F := F) B
  exact ⟨_, F.bundle_iff.mp b, rfl⟩

lemma trim_torComplete_iff : V.TorComplete ↔ W.TorComplete := by
  constructor
  · intro tv
    refine ⟨fun {A} tor => ⟨tor.strict, fun a h hh => ?_⟩⟩
    have tc := TorComplete.completeOn (F.tor tor)
    obtain ⟨x, hx, l⟩ :=
      tc.complete (F.c.cut ∘ a) (fun n => F.c.cut_le_fullT (h n)) (by
        simpa only [Function.comp_apply, F.charge_d1 (h _) (h _)] using hh)
    obtain ⟨y, hy, rfl⟩ := F.c.cut_surjT hx
    exact ⟨_, hy, by simpa only [Function.comp_apply, F.charge_d1 (h _) hy] using l⟩
  · intro tw
    constructor
    intro B
    obtain ⟨A, rfl⟩ := Trim.surj (F := F) B
    intro tor
    refine ⟨tor.strict, fun b h hh => ?_⟩
    choose a ha e using fun n => F.c.cut_surjT (h n)
    obtain ⟨x,hx,l⟩ :=
      (TorComplete.completeOn (F.tor_iff.mp tor)).complete a ha (by
        simpa only [← F.charge_d1 (ha _) (ha _), e])
    exact ⟨_, F.c.cut_le_fullT hx, by simpa only [← e, F.charge_d1 (ha _) hx]⟩

lemma liftReg {A X} (h : V.Reg (F.c.ob A) X) :
    ∃ U, W.Reg A U ∧ F.g.cut U = X := by
  obtain ⟨T, t, rfl⟩ := h.lift
  obtain ⟨S, s, rfl⟩ := F.c.cut_surjT t
  exact ⟨_, (F.bundle_iff.mp h.bundle).reg_of_eq s rfl, (F.eta_cut S).symm⟩

private lemma trim_neutral {A} : V.Neutral (F.c.ob A) ↔ W.Neutral A := by
  constructor
  · intro h
    refine ⟨F.bundle_iff.mp h.bundle, by rw [← F.d, h.eq, zero_mul], fun {X} x => ?_⟩
    rw [← F.deg x, zero_mul]
    exact h.le (F.reg x)
  · intro h
    refine ⟨F.bundle h.bundle, by rw [F.d, h.eq, zero_mul], fun {X} x => ?_⟩
    obtain ⟨U,u,rfl⟩ := F.liftReg x
    rw [F.deg u, zero_mul]
    exact h.le u

lemma trim_scaled_iff : V.Scaled ↔ W.Scaled := by
  constructor
  · intro hv
    constructor
    intro t ht
    obtain ⟨A',B',f,a,b,r,o,i⟩ := Scaled.exists_scale (W := V) t ht
    obtain ⟨A,rfl⟩ := Trim.surj (F := F) A'
    obtain ⟨B,rfl⟩ := Trim.surj (F := F) B'
    rwₒ [← F.c.ob_mul, ← F.c.ob_one] at o
    obtain ⟨g,p,rfl⟩ := F.c.arr_surjT o
    exact ⟨_, _, _, F.trim_neutral.mp a, F.trim_neutral.mp b,
      by rwa [← F.r], p, (F.c.iso_arr_iffT _).mp i⟩
  · intro hw
    constructor
    intro t ht
    obtain ⟨A,B,f,a,b,r,o,i⟩ := Scaled.exists_scale (W := W) t ht
    refine ⟨_, _, F.c.arr f, F.trim_neutral.mpr a, F.trim_neutral.mpr b, (F.r A).trans r, ?_,
      F.c.iso_arrT i⟩
    rwₒ [← F.c.ob_mul, ← F.c.ob_one]
    exact F.c.arr_on o

omit F
section
variable {C D : Sheet} (P : C.Map D) [P.Total] [P.PP]

/-- Object at which a functor is surjective on cuts. -/
@[expose] def _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Map.CoversCuts (P : C.Map D) [P.PP] (A : C.Ob) : Prop :=
  ∀ ⦃W⦄, W ≤ (P.ob A).full → ∃ U, U ≤ A.full ∧ P.cut U = W

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Map.coversCuts_mono {A B : C.Ob} {i : C.Arr}
    (o : i :ₒ A ⟶ B) (m : i.Mono) (b : P.CoversCuts B) : P.CoversCuts A := by
  intro W w
  obtain ⟨U,u,e⟩ := b (W := (P.arr i).map W) (by wt)
  refine ⟨i.comap U, by wt, ?_⟩
  rwₒ [P.cut_comapT, e, (P.mono_arrT m).comap_map]

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Map.coversCuts_epi {A B : C.Ob} {i : C.Arr}
    (o : i :ₒ A ⟶ B) (m : i.Epi) (a : P.CoversCuts A) : P.CoversCuts B := by
  intro W w
  obtain ⟨U,u,e⟩ := a (W := (P.arr i).comap W) (by wt)
  refine ⟨i.map U, by wt, ?_⟩
  rwₒ [P.cut_mapT, e, (P.epi_arrT m).map_comap]

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Map.coversCuts_cell [C.Ab] {A : C.Ob}
    (a : P.CoversCuts A) (l h) : P.CoversCuts (A.cell l h) :=
  P.coversCuts_epi (i := A.cls l h) (by wt) (by wt)
    (P.coversCuts_mono (A.incl_on h) (by wt) a)

end

include F
section
variable [V.Dense]

lemma trim_coversCuts {A} (a : W.Bundle A) : F.g.CoversCuts (W.η.ob A) := by
  intro X x
  rw [← F.eta_ob] at x
  exact Trim.liftCut a (Dense.visible ⟨F.bundle a, x⟩)

instance trim_embeds : F.g.Embeds where
  cut_surj X _ := by
    obtain ⟨A,l,h,f,a,_,o,i⟩ := Trimmed.interval X
    exact fun _ u =>
      F.g.coversCuts_epi o i.epi (F.g.coversCuts_cell (F.trim_coversCuts a.bundle) l h) u

variable [V.Trimmed]

lemma trim_surj_g : Function.Surjective F.g.ob := by
  intro X
  obtain ⟨B,l,h,f,b,lh,o,i⟩ := Trimmed.interval X
  obtain ⟨A,a,rfl⟩ := F.liftBundle b.bundle
  have bh := b.le
  rw [F.eta_ob] at bh o
  obtain ⟨l',bl',rfl⟩ := F.g.cut_surjT (lh.trans bh)
  obtain ⟨h',bh',rfl⟩ := F.g.cut_surjT bh
  rw [← F.g.ob_cellT bl' bh'] at o
  obtain ⟨g,_,_,rfl⟩ := Trim.liftIso o.src i
  exact ⟨_, (F.g.tgt_arr g).symm.trans o.tgt⟩

instance trim_equiv_g : F.g.IsEquiv where
  ess_surj X := by
    obtain ⟨A,rfl⟩ := F.trim_surj_g X
    exact ⟨F.g.link A, by wt⟩

end

/-! ## Forms -/

lemma trim_liftIntegral {A B f} (h : V.Integral (F.c.ob A) (F.c.ob B) f) :
    ∃ g, W.Integral A B g ∧ F.g.arr g = f := by
  obtain ⟨p,o,rfl⟩ := h.lift
  obtain ⟨q,t,rfl⟩ := F.c.arr_surjT o
  exact ⟨_, W.integral_eta (F.bundle_iff.mp h.left) (F.bundle_iff.mp h.right) t,
    (F.eta_arr q).symm⟩

lemma trim_below_iff {A B} (e : W.η.ob A = W.η.ob B) :
    V.Below (F.c.ob A) (F.c.ob B) ↔ W.Below A B := by
  refine ⟨fun h => ⟨?_⟩, F.below⟩
  obtain ⟨g,t,q⟩ := F.trim_liftIntegral h.toIntegral
  rw [F.eta_ob, ← F.g.arr_idT] at q
  have o := t.on
  rwa [(F.g.arr_injT (by wt)).mp q] at t

lemma trim_bundle_inj {A B} (e : W.η.ob A = W.η.ob B) (a : W.Bundle A)
    (h : F.c.ob A = F.c.ob B) : A = B :=
  Below.antisymm ((F.trim_below_iff e).mp (by rw [← h]; exact (F.bundle a).below))
    ((F.trim_below_iff e.symm).mp (by rw [← h]; exact (F.bundle a).below))

/-- Lift a form below F(A). -/
lemma trim_liftBelow {A B} (h : V.Below B (F.c.ob A)) :
    ∃ C, W.Below C A ∧ F.c.ob C = B := by
  obtain ⟨B,b,rfl⟩ := F.liftBundle h.left
  obtain ⟨g,t,q⟩ := F.trim_liftIntegral h.toIntegral
  have i : g.Iso := (F.g.iso_arr_iffT g).mp (by rw [q]; exact Ob.iso_id _)
  have p := W.transport_isom b t.on.src i
  refine ⟨_,p.below t,?_⟩
  rw [F.ob_transport b t.on.src i, q, V.transport_id h.left]

lemma trim_liftAbove {A B} (h : V.Below (F.c.ob A) B) :
    ∃ C, W.Below A C ∧ F.c.ob C = B := by
  obtain ⟨B,b,rfl⟩ := F.liftBundle h.right
  obtain ⟨g,t,q⟩ := F.trim_liftIntegral h.toIntegral
  have i : g.Iso := (F.g.iso_arr_iffT g).mp (by rw [q]; exact Ob.iso_id _)
  have e : g.inv.src = W.η.ob B := by rw [Arr.src_inv,t.on.tgt]
  have p := (W.transport_isom b e i.inv).inv
  rw [i.inv_inv] at p
  refine ⟨_, t.below p, ?_⟩
  have pt := F.isom p
  rw [q,h.eta] at pt
  exact pt.src_unique (V.isom_id h.right)

lemma trim_formComplete [V.FormComplete] : W.FormComplete where
  inc f c inc d := by
    have e (n) : W.η.ob (f n) = W.η.ob (f 0) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [← (inc n).eta, ih]
    obtain ⟨B,l,b⟩ := FormComplete.inc (F.c.ob ∘ f) c (fun n => F.below (inc n))
      (by simpa only [Function.comp_def, F.d])
    obtain ⟨A,a,rfl⟩ := F.trim_liftAbove (l 0)
    exact ⟨_, fun n => (F.trim_below_iff ((e n).trans a.eta)).mp (l n), (F.d A).symm.trans b⟩
  dec f c dec d := by
    have e (n) : W.η.ob (f n) = W.η.ob (f 0) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [(dec n).eta, ih]
    obtain ⟨B,l,b⟩ := FormComplete.dec (F.c.ob ∘ f) c (fun n => F.below (dec n))
      (by simpa only [Function.comp_def, F.d])
    obtain ⟨A,a,rfl⟩ := F.trim_liftBelow (l 0)
    exact ⟨_, fun n => (F.trim_below_iff (a.eta.trans (e n).symm)).mp (l n), (F.d A).symm.trans b⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
