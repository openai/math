module

public import OAI.NumberTheory.Langlands.DG.SeqSection

/-!
# Exhausting scripts by stopping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

variable {R D T : DGCat.{0}} {P : Diag seq R → Prop}

section

/-- A sequence of scripts approximating x, matching longer and longer finite prefixes. -/
def Exhausts {x : (Scripts P).Obj} {E : Diag seq (Scripts P)}
    (w : E ⟶ const x) : Prop :=
  (∀ i : ℕ, Stops i (E.ob i).1) ∧
  (∀ i m : ℕ, m ≤ i → IsIso (atV ((inputs P).h.map (atV w i)) m))

lemma exhaust_build {C : DGCat} (x : C.Obj) (Q : ℕ → C.Obj → Prop)
    (B : ℕ → ∀ {y : C.Obj}, (y ⟶ x) → Prop)
    (h : ∀ n, ∃ y, ∃ p : y ⟶ x, Q n y ∧ B n p)
    (lift : ∀ n {y z}, Q n y → ∀ (p : z ⟶ x), B (n+1) p → ∀ f : y ⟶ x, ∃ a, a ≫ p = f) :
    ∃ E, ∃ w : E ⟶ const x, (∀ n, Q n (E.ob n)) ∧ ∀ n, B n (atV w n) := by
  choose y p s g using h
  choose a ha using fun i => lift i (s i) (p _) (g _) (p i)
  obtain ⟨w,e⟩ := to_const (mk y a) x p (fun i => by rw [mk_step,ha])
  exact ⟨_,w,s,fun i => by rw [e]; exact g i⟩

lemma exhaustion [Stable R] (hp : ∀ n X, Stops n X → P X) (x : (Scripts P).Obj) :
    ∃ E, ∃ w : E ⟶ const x, Exhausts w := by
  have := ((seq ⤇ R).ι_qff P).full
  have := ((seq ⤇ R).ι_qff P).faithful
  have h (n : ℕ) : ∃ y : (Scripts P).Obj, ∃ p : y ⟶ x, Stops n ((inputs P).h.obj y) ∧
      ∀ m : ℕ, m ≤ n → IsIso (atV ((inputs P).h.map p) m) := by
    obtain ⟨Y,f,_,s,g,_⟩ := stop n x.1
    let y : (Scripts P).Obj := ⟨Y,hp n Y s⟩
    obtain ⟨p,e⟩ := (inputs P).h.map_surjective (X := y) (Y := x) f
    exact ⟨y,p,s,by rw [e]; exact g⟩
  apply exhaust_build x (fun n y => Stops n ((inputs P).h.obj y))
    (fun n _ p => ∀ m : ℕ, m ≤ n → IsIso (atV ((inputs P).h.map p) m)) h
  intro i y z s p g f
  obtain ⟨u,hu⟩ := (s.mono (Nat.le_succ i)).lift _ g ((inputs P).h.map f)
  obtain ⟨a,rfl⟩ := (inputs P).h.map_surjective u
  exact ⟨a,(inputs P).h.map_injective (by rw [Functor.map_comp,hu])⟩

end

section

variable {D : DGCat} {X Y : Diag seq D} {n i : ℕ}

lemma Stops.propagate (hx : Stops n X) (hy : Stops n Y)
    (f : X ⟶ Y) (h : IsIso (atV f n)) (hi : n ≤ i) : IsIso (atV f i) := by
  induction i,hi using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    have := hx i hi
    have := hy i hi
    exact IsIso.of_isIso_fac_left (naturality f i)

variable [Stable D]

lemma Stops.cocone (hx : Stops n X) :
    ∃ f : X ⟶ const (X.ob n), atV f n = 𝟙 _ ∧ IsColim f := by
  obtain ⟨Y,p,q,_,hp,_,e⟩ := stop n X
  obtain ⟨r,hr⟩ := hx.lift p hp (𝟙 X)
  have k : atV (r ≫ q) n = 𝟙 _ := by rw [atV_comp, ← e, ← atV_comp, hr, atV_id]
  exact ⟨r ≫ q,k,isColim_of_tail (isConst_const _) ⟨n,fun _ hi =>
    hx.propagate (fun i _ => isConst_const _ i) _ (by rw [k]; infer_instance) hi⟩⟩

lemma IsColim.stopped {f : X ⟶ Y} (h : IsColim f) (hx : Stops n X)
    (hi : n ≤ i) : IsIso (atV f i) := by
  obtain ⟨g,e,hg⟩ := (hx.mono hi).cocone
  obtain ⟨a,rfl⟩ := hg.uniq h
  rw [atV_comp,e,Category.id_comp]
  exact (isoV a i).isIso_hom

end

section

variable {C : Type*} [Category* C] {W X Y Z : C}

lemma Test.iso (e : X ≅ Y) (Z : C) : Test e.hom Z :=
  ⟨fun _ _ eq => (cancel_epi e.hom).mp eq,
   fun a => ⟨e.inv ≫ a, e.hom_inv_id_assoc a⟩⟩

end

section

variable {D : DGCat} {W X Y Z : Diag seq D} {f : W ⟶ X} {g : Y ⟶ Z}

lemma IsColim.square (h : IsColim f) (a : W ≅ Y) (b : X ≅ Z)
    (e : f ≫ b.hom = a.hom ≫ g) : IsColim g := by
  refine ⟨h.isConst.iso b, fun T ht => (Test.iso a T |>.comp_iff g).mp ?_⟩
  have k : Test f T := h.universal T ht
  rw [← e, k.comp_iff]
  exact Test.iso _ _

end

def Send (G : Enh D T) {X Y : Diag seq D} (w : X ⟶ Y) : Prop :=
  IsColim ((G.post seq).h.map w)

lemma Send.iso {G H : Enh D T} {X Y : Diag seq D} {w : X ⟶ Y}
    (h : Send G w) (e : G ≅ H) : Send H w :=
  IsColim.square h ((X.pre T).h.mapIso e) ((Y.pre T).h.mapIso e) (interchange e.hom w)

lemma send_comp (G : Enh D T) (F : Enh R D) {X Y : Diag seq R} (w : X ⟶ Y) :
    Send (G.comp F) w ↔ Send G ((F.post seq).h.map w) := by
  unfold Send
  rw [DGCat.Obj.comp_post, DGCat.Obj.comp_h]
  rfl

lemma Send.other {G : Enh D T} {X Y Z : Diag seq D} {w : X ⟶ Y} {v : X ⟶ Z}
    (h : Send G w) (hw : IsColim w) (hv : IsColim v) : Send G v := by
  obtain ⟨e,rfl⟩ := hw.uniq hv
  exact IsColim.square h (Iso.refl _) ((G.post seq).h.mapIso e) (by
    rw [Iso.refl_hom, Category.id_comp, Functor.map_comp]; rfl)

lemma Stops.comp {X : Diag seq D} {n : ℕ} (hx : Stops n X) (G : Enh D T) :
    Stops n (G.comp X) := by
  intro i hi
  rw [DGCat.Obj.comp_step]
  have := hx i hi
  exact G.h.map_isIso _

lemma IsColim.send_stops [Stable D] [Stable T] {X Y : Diag seq D} {n : ℕ}
    {u : X ⟶ Y} (h : IsColim u) (hx : Stops n X) (G : Enh D T) : Send G u := by
  refine isColim_of_tail (h.isConst.comp G) ⟨n,fun i hi => ?_⟩
  rw [atV_post_enh]
  have := h.stopped hx hi
  exact G.h.map_isIso _

end OAI.NumberTheory.Langlands.DG.seq
