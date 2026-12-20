module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Over
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Rank
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.TensR
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Submodule
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Pixels under isomorphisms, spectator scaling and slicing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

open Sheet Pen Conservation OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} [T.Laws] [Laws]
variable {C : Sheet} [C.Linear KB] [C.Tensor] [C.Compatible KB] [C.Ab]
  [C.Biexact] [C.Rectangle] [C.Length] [C.ProductLength]
variable {F G : Pen T C} {Y : Tests T C}
variable {X l r X' l' r' : HMat ℕ → C.Cut}

section iso

variable {a : HMat ℕ → C.Arr} (f : F.Fine) (g : G.Fine)
    (supp : F.supp = G.supp) (dom : F.dom ⊆ G.dom)
    (iso : F.IsoOn G a F.dom) (y : Y.Good)
include f g supp dom iso y

theorem cutGram_iso (x : F.FlatCut X) (x' : G.FlatCut X')
    (eq : ∀ b ∈ F.dom, (a b).map (X b) = X' b) (w) :
    cutGram F Y X w = cutGram G Y X' w :=
  y.gram_iso (fine_sub f x) (fine_sub g x') supp
    ((iso.sub (x.over Set.Subset.rfl).toStable (x'.over dom).toStable eq).mono
      Set.inter_subset_left) w

private theorem comapCast (x : G.FlatCut X')
    (eq : ∀ b ∈ F.dom, (a b).comap (X' b) = X b) :
    F.FlatCut X ∧ (∀ w, cutGram F Y X w = cutGram G Y X' w) ∧
    ∀ b ∈ F.dom, len (X b) = len (X' b) := by
  have h := (x.comap_iso dom iso).congr (fun _ hb => eq _ hb)
  have e b (hb : b ∈ F.dom) : (a b).map (X b) = X' b := by
    rw [← eq b hb]
    exact (iso.isIso hb).epi.map_comap (by rw [(iso.on hb).tgt]; exact x.le (dom hb))
  refine ⟨h, cutGram_iso f g supp dom iso y h x e, fun b hb => ?_⟩
  rw [← e b hb]
  exact ((iso.isIso hb).mono.len_map (by rw [(iso.on hb).src]; exact h.le hb)).symm

theorem Pixel.comap (p : Pixel G X' l' r')
    (ex : ∀ b ∈ F.dom, (a b).comap (X' b) = X b)
    (el : ∀ b ∈ F.dom, (a b).comap (l' b) = l b)
    (er : ∀ b ∈ F.dom, (a b).comap (r' b) = r b) :
    Pixel F X l r ∧ ∀ b ∈ F.dom,
      gram F Y X l r b = gram G Y X' l' r' b ∧
      layer F Y l r b = layer G Y l' r' b ∧
      rk X l r b = rk X' l' r' b := by
  have cx := comapCast f g supp dom iso y p.flat ex
  obtain ⟨L,gl,rl⟩ := comapCast f g supp dom iso y p.left el
  obtain ⟨R,gr,rr⟩ := comapCast f g supp dom iso y p.right er
  obtain ⟨LX,glx,rlx⟩ := comapCast (X := l ⊓ X) f g supp dom iso y p.left_meet
    (fun _ hb => by simp [Arr.comap_inf,ex _ hb,el _ hb])
  obtain ⟨RX,grx,rrx⟩ := comapCast (X := r ⊓ X) f g supp dom iso y p.right_meet
    (fun _ hb => by simp [Arr.comap_inf,ex _ hb,er _ hb])
  refine ⟨⟨cx.1,L,R,LX,RX,fun hb => ?_⟩, fun b hb => ⟨?_,?_,?_⟩⟩
  · rw [← er _ hb, ← el _ hb]; exact Arr.comap_mono _ (p.le (dom hb))
  · simp [gram, layer, gl, gr, glx, grx]
  · simp [layer, gl, gr]
  · exact congrArg₂ (·-·) (congrArg₂ (·-·) (rl _ hb) (rr _ hb))
      (congrArg₂ (·-·) (rlx _ hb) (rrx _ hb))

end iso

section spectator

variable (f : F.Fine) (S : C.Ob) (y : Y.Good)
include f y

theorem cutGram_tensR (x : F.FlatCut X) (b) :
    cutGram (F.tensR S) Y (fun u => X u * S.full) b = S.rk • cutGram F Y X b := by
  obtain ⟨_,i⟩ := x.iso_tensR_sub S
  exact (y.gram_iso ((fine_sub f x).tensR S.flat)
    (fine_sub (f.tensR S.flat) (x.tensR S)) rfl (i.mono Set.inter_subset_left) b).symm.trans
      (y.gram_tensR (fine_sub f x) S b)

theorem cutGram_congr (x : F.FlatCut X) (e : Set.EqOn X X' F.dom) (b) :
    cutGram F Y X b = cutGram F Y X' b :=
  cutGram_iso f f rfl Set.Subset.rfl (IsoOn.refl ..) y x (x.congr e)
    (fun w hw => by rw [Pen.id,Ob.map_id,inf_eq_left.mpr (x.le hw),e hw]) b

theorem Pixel.tensR (p : Pixel F X l r) :
    let v := fun (k : HMat ℕ → C.Cut) u => k u * S.full
    Pixel (F.tensR S) (v X) (v l) (v r) ∧ ∀ b ∈ F.dom,
      gram (F.tensR S) Y (v X) (v l) (v r) b = S.rk • gram F Y X l r b ∧
      layer (F.tensR S) Y (v l) (v r) b = S.rk • layer F Y l r b ∧
      rk (v X) (v l) (v r) b = S.rk * rk X l r b := by
  intro v
  have lx : Set.EqOn (v (l ⊓ X)) (v l ⊓ v X) F.dom :=
    fun _ hb => S.flat.inf_mul_full (p.left.le hb) (p.flat.le hb)
  have rx : Set.EqOn (v (r ⊓ X)) (v r ⊓ v X) F.dom :=
    fun _ hb => S.flat.inf_mul_full (p.right.le hb) (p.flat.le hb)

  have L := p.left_meet.tensR S
  have R := p.right_meet.tensR S
  have g := f.tensR S.flat
  refine ⟨⟨p.flat.tensR S,p.left.tensR S,p.right.tensR S,L.congr lx,R.congr rx,
    fun hb => mul_le_mul' (p.le hb) le_rfl⟩, ?_⟩
  intro b hb
  have lay : layer (F.tensR S) Y (v l) (v r) b = S.rk • layer F Y l r b := by
    simp [layer,v, cutGram_tensR f S y p.left, cutGram_tensR f S y p.right, smul_sub]
  refine ⟨?_, lay, ?_⟩
  · rw [gram,gram,lay,smul_sub]
    unfold layer
    rw [← cutGram_congr g y L lx, ← cutGram_congr g y R rx,
      cutGram_tensR f S y p.left_meet, cutGram_tensR f S y p.right_meet, smul_sub, smul_sub]
  · have sc {k} (hk : F.FlatCut k) : len (v k b) = len (k b) * S.rk :=
      Cut.len_mul (hk.le hb) le_rfl
    rw [rk, ← Pi.inf_apply, ← Pi.inf_apply, ← lx hb, ← rx hb,
      sc p.left, sc p.right, sc p.left_meet, sc p.right_meet]
    simp only [Pi.inf_apply,rk]; ring

end spectator

variable [Eul.GramTheory] {s : Finset ℕ} {c : HMat ℕ}
    (f : F.Fine) (y : Y.Good) (hs : s ⊆ F.supp)
include f y hs

theorem cutGram_slice (x : F.FlatCut X) {b} (hb : b ∈ (F.slice s c).dom) :
    cutGram (F.slice s c) Y (fun u => X (u+c)) b =
      (cutGram F Y X (b+c)).onSet s :=
  y.gram_slice (fine_sub f x) hs ⟨_,hb⟩ hb.1.on

theorem Pixel.slice (p : Pixel F X l r) :
    let v := fun (k : HMat ℕ → C.Cut) u => k (u+c)
    Pixel (F.slice s c) (v X) (v l) (v r) ∧ ∀ b ∈ (F.slice s c).dom,
      gram (F.slice s c) Y (v X) (v l) (v r) b = (gram F Y X l r (b+c)).onSet s ∧
      layer (F.slice s c) Y (v l) (v r) b = (layer F Y l r (b+c)).onSet s := by
  intro v
  refine ⟨⟨p.flat.slice ..,p.left.slice ..,p.right.slice ..,
    p.left_meet.slice ..,p.right_meet.slice ..,fun hb => p.le hb.2⟩, ?_⟩

  intro b hb
  have lay {k j} (hk : F.FlatCut k) (hj : F.FlatCut j) :
      layer (F.slice s c) Y (v k) (v j) b = (layer F Y k j (b+c)).onSet s := by
    simp [layer,v,cutGram_slice f y hs hk hb,cutGram_slice f y hs hj hb]
  refine ⟨?_, lay p.left p.right⟩
  have iv k j : v k ⊓ v j = v (k ⊓ j) := rfl
  simp only [iv, gram, HMat.onSet_sub]
  exact congrArg₂ (· - ·) (lay p.left p.right) (lay p.left_meet p.right_meet)

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
