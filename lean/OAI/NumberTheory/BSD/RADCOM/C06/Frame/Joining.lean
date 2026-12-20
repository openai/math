module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Join
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.FinJoin
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Limit
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Interchange

/-! Existence and functoriality of frame joins. -/

namespace OAI.NumberTheory.BSD.RADCOM.SF.Frame

open Sheet

variable {T : Tower} {C : Sheet} {p q : Finset Pos} {A B F G : Frame T C}
  {u v : HMat ℕ} {x y : Pos} {i j : Set Pos}
open Filter

variable {ι : Type} {U : Ultrafilter ι}

lemma Covers.union {p q : ι → Set Pos} (a : Covers U i p) (b : Covers U j q) :
    Covers U (i ∪ j) (fun n => p n ∪ q n) := by
  rintro x (h|h)
  · exact (a x h).mono fun _ => Or.inl
  · exact (b x h).mono fun _ => Or.inr

section

variable [UPTheory] [C.Tensor] [C.Reg] [C.Rectangle] [C.Length] [C.ProductLength]

structure StableEntries (R : C.Ret U) (Y : ι → Frame T C) : Prop where
  obj {u : HMat ℕ} {X} : (∀ᶠ n in U, (Y n).obj u = X) → (ulim R Y).obj u = X
  map {u v : HMat ℕ} {s f} : (∀ᶠ n in U, (Y n).map u v s = f) → (ulim R Y).map u v s = f
  sw {x y : Pos} {u : HMat ℕ} {f} : (∀ᶠ n in U, (Y n).sw x y u = f) → (ulim R Y).sw x y u = f

lemma eventually_stable (U : Ultrafilter ι) (Y : ι → Frame T C) :
    ∀ᶠ R in C.returns U, StableEntries R Y := by
  filter_upwards [returns_all fun n => eventually_ulim_const U (Y n)] with R e
  constructor
  · intro u X h
    obtain ⟨n,rfl⟩ := h.exists
    rw [← e n, ulim_obj, ulim_obj]
    exact ROb_eq R h
  · intro u v s f h
    obtain ⟨n,rfl⟩ := h.exists
    rw [← e n]
    exact RArr_eq R h
  · intro x y u f h
    obtain ⟨n,rfl⟩ := h.exists
    rw [← e n]
    exact RArr_eq R h

variable [C.Sat] [C.Linear KB] [T.Laws] [Pen.Laws]
  [C.Compatible KB] [C.Biexact]

public lemma exists_join (d : Apart i j) (a : A.Ready i) (b : B.Ready j) :
    ∃ F, Join i j A B F := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
  obtain ⟨p,hp,cp⟩ := covers_nat U i
  obtain ⟨q,hq,cq⟩ := covers_nat U j
  choose Y h using fun n => fin_join (d.mono (hp n) (hq n)) (a.mono (hp n)) (b.mono (hq n))
  have cv := cp.union cq
  have fit : Fits U Y (i ∪ j) :=
    cv.fits (.of_forall fun n => (h n).ready)
      ⟨(A.obj 0 * B.obj 0).rk, .of_forall fun n => by simp [(h n).obj_zero]⟩
  obtain ⟨R,hr,e⟩ := ((eventually_returns_linear U C KB).and (eventually_stable U Y)).exists
  refine ⟨ulim R Y, d, a, b, fit.ready R cv (.of_forall fun n => (h n).ready), ?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    apply e.obj
    filter_upwards [cp.good hu, cq.good hv] with n hu hv
    exact (h n).obj hu hv
  · intro u v u' v' s t hu hv hu' hv' hs ht
    apply e.map
    filter_upwards [cp.good hu, cq.good hv, cp.good hu', cq.good hv'] with n hu hv hu' hv'
    exact (h n).map hu hv hu' hv' hs ht
  · intro x y u v s hu hv
    apply e.sw
    filter_upwards [cp.sw s, cp.good hu, cq.good hv] with n s hu hv
    exact (h n).sw_left s hu hv
  · intro x y u v s hu hv
    apply e.sw
    filter_upwards [cq.sw s, cp.good hu, cq.good hv] with n s hu hv
    exact (h n).sw_right s hu hv

omit [C.Linear KB] [T.Laws] [Pen.Laws] [C.Compatible KB] [C.Biexact] in
lemma ent_of_fin {f} (h : ∀ p : Finset Pos, (↑p : Set Pos) ⊆ i → F.Ent p G f) :
    F.Ent i G f := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
  obtain ⟨p,hp,c⟩ := covers_nat U i
  obtain ⟨R,hr,hf,hg⟩ := ((eventually_keeps U f).and
    ((eventually_ulim_const U F).and (eventually_ulim_const U G))).exists
  rw [← hf, ← hg, ← hr.arr_eq]
  exact Fits.ent R (.const F) (.const G) c (.of_forall fun n => h _ (hp n))

end

variable [C.Tensor] {S D : C.Ob}
open Arr Ob

private lemma nat
    {X X' Y Y' : C.Ob} {f g f' g' a b a' b' : C.Arr}
    (ha : a :ₒ X ⟶ X') (hb : b :ₒ Y ⟶ Y')
    (fa : f.tgt = a'.src) (gb : g.tgt = b'.src)
    (fx : f'.src = X' * S) (gy : g'.src = Y' * D)
    (nf : a' ⊚ f = f' ⊚ a * S.id) (ng : b' ⊚ g = g' ⊚ b * D.id) :
    a'*b' ⊚ f*g ⊚ interchange X Y S D =
      (f'*g' ⊚ interchange X' Y' S D) ⊚ a*b*(S*D).id := by
  have si : S.id :ₒ S ⟶ S := ⟨rfl,rfl⟩
  have di : D.id :ₒ D ⟶ D := ⟨rfl,rfl⟩
  rw [← comp_assoc, ← comp_mul_comp fa gb, nf, ng,
     comp_mul_comp (by simp [ha.tgt, fx]) (by simp [hb.tgt, gy]),
     comp_assoc, comp_assoc, id_mul, interchange_nat_on ha hb si di]

omit [C.Tensor] in
private lemma sw_zero (F : Frame T C) (x y) :
    F.sw x y 0 :ₒ F.obj 0 ⟶ F.obj 0 := by simp

private lemma hom_zero {f} (h : (F.tensor S).Hom i G f) (s : Sw i x y) :
    G.sw x y 0 ⊚ f 0 = f 0 ⊚ F.sw x y 0 * S.id := by
  simpa using h.comm s .zero

private lemma hom_id {f} (h : (F.tensor S).Hom i G f) :
    (G.obj 0).id ⊚ f 0 = f 0 ⊚ (F.obj 0).id * S.id := by
  rw [← Ob.id_mul, id_comp (h.on .zero).tgt, ← tensor_obj, comp_id (h.on .zero).src]

variable [C.Length] [C.Linear KB]

private lemma Join.sw_left_zero (h : Join i j A B F) (s : Sw i x y) :
    F.sw x y 0 = A.sw x y 0 * (B.obj 0).id := by
  simpa using h.sw_left s .zero .zero

private lemma Join.sw_right_zero (h : Join i j A B F) (s : Sw j x y) :
    F.sw x y 0 = (A.obj 0).id * B.sw x y 0 := by
  simpa using h.sw_right s .zero .zero

public lemma weave_join [UPTheory] [T.Laws] [Pen.Laws] [C.Reg]
    [C.Rectangle] [C.ProductLength] [C.Sat] [Laws T C] {A' B'} {f g}
    (h : Join i j A B F) (k : Join i j A' B' G)
    (hf : (A.tensor S).Ent i A' f) (hg : (B.tensor D).Ent j B' g) :
    (F.tensor (S*D)).Ent (i ∪ j) G
      (f * g ⊚ ((A.obj 0).id * (B.obj 0).swap S * D.id)) := by
  obtain ⟨f,hf,rfl⟩ := hf
  obtain ⟨g,hg,rfl⟩ := hg
  apply ent_of_fin
  intro z hz
  obtain ⟨p,q,hp,hq,rfl⟩ := split_pat hz
  rw [Finset.coe_union] at hz ⊢
  refine ent_box (h.apart.disj hp hq)
    ((h.ready.valid.mono hz).tensor _) (k.ready.valid.mono hz)
    (fun u v => f u * g v ⊚ interchange (A.obj u) (B.obj v) S D) ?_ ?_ ?_
  · intro u v hu hv
    have hu := hu.good hp
    have hv := hv.good hq
    rw [tensor_obj, h.obj hu hv, k.obj hu hv]
    exact ((hf.on hu).mul (hg.on hv)).comp (interchange_on ..)
  · intro u v u' v' s t hu hv hu' hv' hs ht
    have hu := hu.good hp
    have hv := hv.good hq
    have hu' := hu'.good hp
    have hv' := hv'.good hq
    rw [tensor_map, h.map hu hv hu' hv' hs ht, k.map hu hv hu' hv' hs ht]
    exact nat (A.map_on ..) (B.map_on ..)
      (by simp [(hf.on hu).tgt]) (by simp [(hg.on hv).tgt])
      (hf.on hu').src (hg.on hv').src (hf.natural hu hu' hs) (hg.natural hv hv' ht)
  · intro x y s
    rw [tensor_sw]
    rcases h.apart.sw (s.mono hz) with s|s
    · rw [h.sw_left_zero s, k.sw_left_zero s]
      exact nat (sw_zero ..) ⟨rfl,rfl⟩
        (by simp [(hf.on .zero).tgt]) (hg.on .zero).tgt
        (hf.on .zero).src (hg.on .zero).src (hom_zero hf s) (hom_id hg)
    · rw [h.sw_right_zero s, k.sw_right_zero s]
      exact nat ⟨rfl,rfl⟩ (sw_zero ..)
        (hf.on .zero).tgt (by simp [(hg.on .zero).tgt])
        (hf.on .zero).src (hg.on .zero).src (hom_id hf) (hom_zero hg s)

end OAI.NumberTheory.BSD.RADCOM.SF.Frame
