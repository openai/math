module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Weld

/-!
# Subdivision along a curve square

A pullback on globals with reflection of depth up to a cost;
the resulting Laurent sections also form a pullback.
Here we also assume the left restriction is surjective on
global sections for hot depths (ample twist).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


namespace Curve

variable {R : Type} [Ring R]
variable {X Y Z M : Curve R}

def Hom.Follows (p : X.Hom Y) (A : X.Fil) (B : Y.Fil) :=
  ∀ v t, Set.MapsTo (p.loc v) (A.tail v t) (B.tail v t)

structure Joint (A : X.Fil) (B : Y.Fil) (C : Z.Fil) (D : M.Fil)
    (p : X.Hom Y) (q : X.Hom Z) (l : Y.Hom M) (r : Z.Hom M)
    (g : Holes) : Prop where
  ga : A.Good
  gb : B.Good
  gc : C.Good
  gd : D.Good
  comm (v x) : l.loc v (p.loc v x) = r.loc v (q.loc v x)
  fp : p.Follows A B
  fq : q.Follows A C
  fl : l.Follows B D
  fr : r.Follows C D
  weld : Solder p.glob q.glob l.glob r.glob
  reflect {d x} : p.glob x ∈ B.reg d → q.glob x ∈ C.reg d → x ∈ A.reg (d-g)
  lift : ∃ T, ∀ d, charge d ≤ T → D.reg d ≤ (B.reg d).map l.glob

private lemma hot (d : Holes) (T : ℝ) (v : VPlace) :
    ∃ e ≤ d, charge e ≤ T ∧ ∀ w ≠ v, e w = d w := by
  let x := min 0 (T - charge d)
  refine ⟨d + Finsupp.single v x, ?_, ?_, fun w h => by simp [Ne.symm h]⟩
  · simpa using (Finsupp.single_le_single (i:=v)).mpr (show x ≤ 0 from min_le_left ..)
  · rw [map_add,charge_single]
    linarith [show x ≤ T - charge d from min_le_right ..]

private lemma preset (d : Holes) (v : VPlace) (t : ℝ) :
    ∃ e : Holes, e v = t ∧ ∀ w ≠ v, e w ≤ d w :=
  ⟨d + Finsupp.single v (t-d v), by simp, fun w h => by simp [Ne.symm h]⟩

namespace Joint

variable {A : X.Fil} {B : Y.Fil} {C : Z.Fil} {D : M.Fil}
  {p : X.Hom Y} {q : X.Hom Z} {l : Y.Hom M} {r : Z.Hom M} {g : Holes}

variable (h : Joint A B C D p q l r g)
include h

private lemma one (v : VPlace) {t : ℝ} (x : X.A)
    (y : p.loc v (X.ev v x) ∈ B.tail v t)
    (z : q.loc v (X.ev v x) ∈ C.tail v t) :
    X.ev v x ∈ A.tail v (t - g v) := by
  obtain ⟨a,ha⟩ := h.gb.finite (p.glob x)
  obtain ⟨b,hb⟩ := h.gc.finite (q.glob x)
  obtain ⟨d,hv,hd⟩ := preset (a⊓b) v t
  have : x ∈ A.reg (d-g) := by
    apply h.reflect <;> refine Fil.mem_reg _ |>.mpr (fun w => ?_) <;>
      obtain rfl|ne := eq_or_ne w v
    · rwa [hv,← p.comm]
    · exact B.anti w ((hd w ne).trans (inf_le_left (a := a) (b := b) w))
        (B.mem_reg.mp ha w)
    · rwa [hv,← q.comm]
    · exact C.anti w ((hd w ne).trans (inf_le_right (a := a) (b := b) w))
        (C.mem_reg.mp hb w)
  simpa [hv] using A.mem_reg.mp this v

lemma tail (v : VPlace) {t : ℝ} (x : X.L v)
    (y : p.loc v x ∈ B.tail v t) (z : q.loc v x ∈ C.tail v t) :
    x ∈ A.tail v (t - g v) := by
  obtain ⟨a,ha⟩ := h.ga.dense v (max t (t-g v)) x
  rw [← sub_add_cancel x (X.ev v a)]
  have hb := A.anti v (le_max_left ..) ha
  refine Submodule.add_mem _ (A.anti v (le_max_right ..) ha) (h.one v a ?_ ?_)
  · have hc := h.fp v t hb
    rw [map_sub] at hc
    simpa using Submodule.sub_mem _ y hc
  · have hc := h.fq v t hb
    rw [map_sub] at hc
    simpa using Submodule.sub_mem _ z hc

private lemma correction (v : VPlace) {t : ℝ} (x : M.A)
    (hx : M.ev v x ∈ D.tail v t) :
    ∃ y, Y.ev v y ∈ B.tail v t ∧ l.glob y = x := by
  obtain ⟨T,L⟩ := h.lift
  obtain ⟨d,hd⟩ := h.gd.finite x
  obtain ⟨e,ev,he⟩ := preset d v t
  have xe : x ∈ D.reg e := by
    refine D.mem_reg.mpr fun u => ?_
    obtain rfl|ne := eq_or_ne u v
    · rwa [ev]
    · exact D.anti u (he _ ne) (D.mem_reg.mp hd u)
  let := vplace_nontrivial
  obtain ⟨w,ne⟩ := exists_ne v
  obtain ⟨f,fe,c,s⟩ := hot e T w
  obtain ⟨y,hy,eq⟩ := (L f c) (D.reg_anti fe xe)
  exact ⟨y, by rw [←ev,←s v (Ne.symm ne)]; exact B.mem_reg.mp hy v, eq⟩

private lemma approximate (v : VPlace) (y : Y.L v) (z : Z.L v)
    (e : l.loc v y = r.loc v z) (t : ℝ) :
    ∃ x : X.L v, y - p.loc v x ∈ B.tail v t ∧ z - q.loc v x ∈ C.tail v t := by
  obtain ⟨a,ha⟩ := h.gb.dense v t y
  obtain ⟨b,hb⟩ := h.gc.dense v t z
  have l1 := h.fl v t ha
  have r1 := h.fr v t hb
  rw [map_sub,e,l.comm] at l1
  rw [map_sub,r.comm] at r1
  obtain ⟨c,hc,eq⟩ := h.correction v (t := t) (l.glob a - r.glob b)
    (by simpa using Submodule.sub_mem _ r1 l1)
  obtain ⟨x,f,g⟩ := h.weld.patch (a-c) b (by rw [map_sub,eq,sub_sub_cancel])
  refine ⟨X.ev v x, ?_, ?_⟩
  · rw [p.comm,f,map_sub,sub_sub_eq_add_sub]
    simpa [add_sub_right_comm] using Submodule.add_mem _ ha hc
  · rwa [q.comm,g]

lemma laurent (v : VPlace) :
    Solder (p.loc v) (q.loc v) (l.loc v) (r.loc v) where
  comm := h.comm v
  unique {x x'} e f := by
    refine sub_eq_zero.mp (h.ga.sep v _ fun t => ?_)
    simpa using h.tail v (t:=t+g v) (x-x') (by simp [e]) (by simp [f])
  patch y z hz := by
    let bump t := max t (t+g v)
    choose x ep eq using fun t => h.approximate v y z hz (bump t)
    have cauchy (t s) (ts : t ≤ s) : x s - x t ∈ A.tail v t := by
      have bs : bump t ≤ bump s := max_le_max ts (by simpa using ts)
      have lo : t ≤ bump t - g v := le_sub_iff_add_le.mpr (le_max_right ..)
      refine A.anti v lo (h.tail v _ ?_ ?_)
      · simpa using Submodule.sub_mem _ (ep t) (B.anti v bs (ep s))
      · simpa using Submodule.sub_mem _ (eq t) (C.anti v bs (eq s))
    obtain ⟨a,ha⟩ := h.ga.complete _ _ cauchy
    refine ⟨a, sub_eq_zero.mp (h.gb.sep v _ (fun t => ?_)),
      sub_eq_zero.mp (h.gc.sep v _ (fun t => ?_))⟩
    · simpa using Submodule.sub_mem _ (h.fp v t (ha t))
        (B.anti v (le_max_left t _) (ep t))
    · simpa using Submodule.sub_mem _ (h.fq v t (ha t))
        (C.anti v (le_max_left t _) (eq t))

lemma mer {S : Finset VPlace} (support : Here S g) (x : X.A)
    (y : p.glob x ∈ B.mer S) (z : q.glob x ∈ C.mer S) : x ∈ A.mer S := by
  refine A.mem_mer.mpr fun v hv => ?_
  simpa [support v hv] using h.one v x (t := 0)
    (by rw [p.comm]; exact B.mem_mer.mp y v hv)
    (by rw [q.comm]; exact C.mem_mer.mp z v hv)

lemma mer_lift {S : Finset VPlace} (ne : S.Nonempty) :
    D.mer S ≤ (B.mer S).map l.glob := by
  classical
  intro x hx
  obtain ⟨v,hv⟩ := ne
  obtain ⟨T,L⟩ := h.lift
  obtain ⟨d,hd⟩ := h.gd.finite x
  let e := d.filter (· ∈ S)
  have xe : x ∈ D.reg e := by
    refine D.mem_reg.mpr fun w => ?_
    by_cases hw : w ∈ S
    · simpa [e,Finsupp.filter_apply,hw] using D.mem_reg.mp hd w
    · simpa [e,Finsupp.filter_apply,hw] using D.mem_mer.mp hx w hw
  obtain ⟨f,fe,c,s⟩ := hot e T v
  have ff : Here S f :=
    fun w hw => (s _ (by rintro rfl; contradiction)).trans (by simp [e,hw])
  obtain ⟨y,hy,eq⟩ := L f c (D.reg_anti fe xe)
  exact ⟨y,B.reg_mer ff hy,eq⟩

end Joint

/-- Four maps on principal parts respecting representatives. -/
structure Photo (A : X.Fil) (B : Y.Fil) (C : Z.Fil) (D : M.Fil)
    (p : X.Hom Y) (q : X.Hom Z) (l : Y.Hom M) (r : Z.Hom M)
    (S : Finset VPlace)
    (P : A.P S →ₗ[R] B.P S) (Q : A.P S →ₗ[R] C.P S)
    (L : B.P S →ₗ[R] D.P S) (O : C.P S →ₗ[R] D.P S) : Prop where
  p_mk (x) : P (X.mkP S _ x) = Y.mkP S _ (fun v => p.loc v (x v))
  q_mk (x) : Q (X.mkP S _ x) = Z.mkP S _ (fun v => q.loc v (x v))
  l_mk (x) : L (Y.mkP S _ x) = M.mkP S _ (fun v => l.loc v (x v))
  r_mk (x) : O (Z.mkP S _ x) = M.mkP S _ (fun v => r.loc v (x v))

namespace Joint

variable {A : X.Fil} {B : Y.Fil} {C : Z.Fil} {D : M.Fil}
  {p : X.Hom Y} {q : X.Hom Z} {l : Y.Hom M} {r : Z.Hom M} {g : Holes}

variable {S : Finset VPlace} {P : A.P S →ₗ[R] B.P S} {Q : A.P S →ₗ[R] C.P S}
  {L : B.P S →ₗ[R] D.P S} {O : C.P S →ₗ[R] D.P S}

variable (h : Joint A B C D p q l r g)
include h

lemma parts (support : Here S g) (hne : S.Nonempty)
    (f : Photo A B C D p q l r S P Q L O) :
    Solder P Q L O where
  comm x := by
    obtain ⟨x,rfl⟩ := mkP_surj x
    rw [f.p_mk,f.q_mk,f.l_mk,f.r_mk]
    exact congrArg _ (funext fun v => h.comm v _)
  unique {x x'} e k := by
    have hx : P (x-x') = 0 := by rw [map_sub,e,sub_self]
    have hx' : Q (x-x') = 0 := by rw [map_sub,k,sub_self]
    rw [← sub_eq_zero]
    generalize x-x' = a at *
    obtain ⟨x,rfl⟩ := mkP_surj a
    rw [f.p_mk,mkP_zero] at hx
    rw [f.q_mk,mkP_zero] at hx'
    obtain ⟨b,hb,eb⟩ := hx
    obtain ⟨c,hc,ec⟩ := hx'
    have eq : l.glob b = r.glob c := by
      let v : ↥S := ⟨hne.choose,hne.choose_spec⟩
      apply h.gd.inj v
      rw [← l.comm,← r.comm,eb v,ec v,h.comm]
    obtain ⟨u,rfl,rfl⟩ := h.weld.patch b c eq
    exact mkP_zero.mpr ⟨u,h.mer support u hb hc, fun v => (h.laurent v).unique
      (by rw [p.comm]; exact eb v) (by rw [q.comm]; exact ec v)⟩
  patch y z hz := by
    obtain ⟨y,rfl⟩ := mkP_surj y
    obtain ⟨z,rfl⟩ := mkP_surj z
    rw [f.l_mk,f.r_mk,←sub_eq_zero,←map_sub,mkP_zero] at hz
    obtain ⟨m,hm,em⟩ := hz
    obtain ⟨b,hb,rfl⟩ := h.mer_lift hne hm
    have eq (v : ↥S) : l.loc v (y v - Y.ev v b) = r.loc v (z v) := by
      rw [map_sub,l.comm,em v,Pi.sub_apply,sub_sub_cancel]
    choose x ex fx using fun v : ↥S => (h.laurent v).patch _ _ (eq v)
    refine ⟨X.mkP S _ x, ?_, ?_⟩
    · rw [f.p_mk, eq_comm, ←sub_eq_zero, ← map_sub, mkP_zero]
      exact ⟨b,hb,fun v => by rw [Pi.sub_apply,ex v,sub_sub_cancel]⟩
    · rw [f.q_mk]
      exact congrArg _ (funext fx)

lemma range (support : Here S g) (hne : S.Nonempty)
    (f : Photo A B C D p q l r S P Q L O)
    (d t : Holes) (low : t ≤ d-g)
    (cold : Function.Injective (D.stack S (D.mer S) d))
    (x : A.P S)
    (hp : P x ∈ (B.stack S (B.mer S) d).range)
    (hq : Q x ∈ (C.stack S (C.mer S) d).range) :
    x ∈ (A.stack S (A.mer S) t).range := by
  obtain ⟨y,ey⟩ := hp
  obtain ⟨z,ez⟩ := hq
  change Y.mkP S _ (fun v => y v) = _ at ey
  change Z.mkP S _ (fun v => z v) = _ at ez
  have w := h.parts support hne f
  have e := w.comm x
  rw [← ey,← ez,f.l_mk,f.r_mk] at e
  have u := cold (show D.stack S (D.mer S) d
    (fun v => ⟨_,h.fl v _ (y v).2⟩) =
    D.stack S _ d (fun v => ⟨_,h.fr v _ (z v).2⟩) from e)
  have eq (v : ↥S) : l.loc v (y v) = r.loc v (z v) :=
    congrArg Subtype.val (congrFun u v)
  choose a ea fa using fun v : ↥S => (h.laurent v).patch _ _ (eq v)
  have ha (v : ↥S) : a v ∈ A.tail v (t v) := by
    apply A.anti v (low v)
    exact h.tail v _ (by rw [ea]; exact (y v).2) (by rw [fa]; exact (z v).2)
  refine ⟨fun v => ⟨a v,ha v⟩, ?_⟩
  change X.mkP S _ a = x
  apply w.unique
  · rw [f.p_mk,←ey]
    exact congrArg _ (funext ea)
  · rw [f.q_mk,←ez]
    exact congrArg _ (funext fa)

end Joint
end Curve

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
