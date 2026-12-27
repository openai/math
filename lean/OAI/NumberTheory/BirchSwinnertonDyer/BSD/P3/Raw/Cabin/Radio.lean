module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Raster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Seats.Trunk

/-!
# Realizing a jet column on pin and leg and lifting to sections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Filter Opposite

namespace BSD.P3.Raw.Cabin
open P4 Etui Pin P2 Wide Rect Backdrop Sound Landing Common Hodge

variable {C : Context} {b : Cabin C}
variable (Y : Primary) (I : Slab) (c : ℝ) (p : Nat.Primes)

namespace Covers
variable {D : Sheet C} {a : Spokes} (h : b.Covers D a) (n : ℕ)

abbrev stemPin (x : Y.obj.ι → AInf p) (d : ℝ) :=
  h.pipeBud p n Y c (sprig p n x) ≫ (D.hull a Y c p n).jetπ 0 d

lemma emits_stem (x : Y.obj.ι → AInf p)
    {t : Ceiling} (z : t (.finite p) = -0) (l : 0 ≤ t) (d) :
    Emits (e:=b.dock a) Y c x (h.room.albumW p) (h.albumR (Y.pitch c) p d z) n
      (h.stemPin Y c p n x d) := by
  have e : Emits (e:=b.dock a) Y c x (h.room.albumW p)
      (h.album (Y.pitch c) p (dial0 (.finite p) d)) n (h.stemPin Y c p n x d) :=
    ⟨b.anchor p n a d,h.trunk p n d,h.says_pipeBud ..⟩
  have w : Dial (.finite p) (d-0) t 0 d := ⟨z,rfl⟩
  have k := e.next (h.sings_tr (Y.pitch c) p n (dial0 _ _) w l le_rfl)
    (h.restrict_note p n (.finite p) (sub_zero _).le)
  erw [BandData.tr_refl,comp_id] at k
  exact k

lemma stem_hom (x : Y.obj.ι → AInf p) (v : ℕ) (d) :
    (glow D p n).hom ≫ h.stemPin Y c p n (v • x) d =
      v • (h.col Y c p n (sprig p n x) ≫ (D.hull a Y c p n).jetπ 0 d) := by
  rw [stemPin,← assoc,← pipeJet_bud,sprig_times,map_nsmul,
    Preadditive.nsmul_comp,col_eq_pipe]

open SharedCat WX LegTwist Local
variable {p} {ps : List (Cut b.W.T)} {t : b.W.T}
variable {L : Cut Leg} {X Y : Dress C}

lemma crestClear (h : b.Covers D a) {α : ℝ} {τ q : ℕ}
    (e : b.Clasp D a p ps t L 0)
    (A : Primary)
    (hc : b.W.Chamber ps (b.dock a) α (grid p q) τ)
    (r : (b.locket a 1 ps t).Film () X)
    (s : (b.locket a (A.pitch (grid p q)) ps t).Film () Y)
    (g : D.lamp ⟶ X.raw)
    (w : ∀ n, (h.room.tapeW p n).Recites ((e.cuff r).tape n) ((channel C p n).map g))
    (ok : Vapor.Inside p α (grid p q) q)
    (d : A.dR p) {x} (align : Vapor.Align A τ q d x) :
    ∃ v : ℕ, 0 < v ∧ ∃ f : bell p D.lamp ⟶ bell p Y.raw,
      peal p f = v • (g.finite p ≫ gleam A p hc r s d) ∧
      ∀ n, Emits (e:=b.dock a) A (grid p q) (v • x) (h.room.albumW p)
        (e.cuff s) n (rawFiMap p (op n) f) := by
  obtain ⟨v,pos,f,eq,k⟩ := spark A p hc r s e d
  refine ⟨v,pos,(C.R.floorF p).map g ≫ f, ?_, fun n => ?_⟩
  · rw [peal_comp,peal_floor,eq]
    exact Preadditive.comp_nsmul ..
  obtain ⟨u,rep,hk,say⟩ := k n
  rw [rawFiMap_comp,rawFiMap_floor]
  refine ⟨hk.moored_leg,(w n).step,?_⟩
  rw [sprig_times,map_nsmul]
  erw [(b.radio p n).leg_glint hk A ok align rep]
  exact (w n).says_hom.comp say

end Covers
namespace Seats

variable {a : C.Coast}
variable (e : b.Seats a)

/-- Lift phase column and leg column together, matching to width d. -/
lemma transmit
    {x : Y.obj.ι → AInf p} (v : ℕ)
    (f : bell p (Sheet.base C).lamp ⟶
      bell p ((nominal C).legging Y a.val I c 0).raw)
    (em : ∀ n, Emits (e:=b.dock a.val.uniform) Y c (v • x) (e.covers.room.albumW p)
      (e.legAlbum Y I c p 0) n (rawFiMap p (op n) f))
    (d : ℝ) :
    let X := (C.buoy Y a).toShore
    let w := Place.finite p
    let F := (powerEval C.R p).flip
    ∀ᶠ t in comap deg atTop, ∀ (z : t w = 0) (_ : 0 ≤ t) (h : (X.X c).High t),
      ∃ g : F.obj (Sheet.base C).lamp ⟶ F.obj ((X.X c).E t), ∀ n,
        g.app n ≫ (F.map ((nominal C).legRes Y a.val I c t)).app n =
          rawFiMap p n f ≫ (F.map ((nominal C).legInc Y a.val I c 0 t)).app n ∧
        ((Sheet.base C).litAt ((powerTower p).obj n)).hom ≫
          g.app n ≫ (F.map ((X.X c).read w d h
            (show 0 ≤ _ from by rw [z, neg_zero]))).app n =
              v • (e.covers.col Y c p n.unop (sprig p n.unop x) ≫
                (((X.test p n).X c).band w).jetπ 0 d) := by
  intro X w F
  filter_upwards [e.tall Y I c p d] with t u z l h
  obtain ⟨s,res,read,⟨k⟩⟩ := u z h
  obtain ⟨g,hg⟩ := together k
    (fun n => (em n).next (e.recites_legInc Y I c p l n) (Sense.restr _ (by exact fun _ => id)))
    (fun n => e.covers.emits_stem Y c p n (v • x) (zero_cap z) l d)
    (((e.legClasp Y I p 0).cuff (e.legFilmZero Y I)).tie)
    ((e.covers.albumR 1 p d (zero_cap z)).tie)
  erw [res,read] at hg
  refine ⟨g,fun n => ⟨(hg n.unop).1,?_⟩⟩
  exact (congrArg (_ ≫ ·) (hg n.unop).2).trans (e.covers.stem_hom Y c p n.unop x v d)


private lemma clearScale {X : Type*} [Category* X] [Preadditive X]
    {w x y z : X} {l : w ⟶ x} {g : x ⟶ y} {s : y ⟶ z}
    {f : w ⟶ y} {u : w ⟶ z} {n : ℕ}
    (e : f = n • (l ≫ g)) (h : l ≫ g ≫ s = u) :
    f ≫ s = n • u := by
  rw [e,Preadditive.nsmul_comp,Category.assoc,h]

open Local Sheet
variable {Y p} {i : ℝ} {q : ℕ}

lemma flameTrans {a} (e : b.Seats ⟨.single i, a⟩) (P : Pool C) (hp : i ∉ P.active)
    (I : Slab) (lo : 0 ≤ I.bottom) (hi : I.hi ≤ grid p q)
    (d : Y.dR p) {x} (align : Vapor.Align Y Y.height q d x) :
    let c := grid p q
    let s : C.Coast := ⟨.single i, a⟩
    ∃ v : ℕ, 0 < v ∧
      ∃ f : bell p (Sheet.base C).lamp ⟶
          bell p ((nominal C).legging Y (.single i) I c 0).raw,
      peal p f ≫ ((nominal C).stepMap Y (.single i) I c 0).toFinite p =
        v • ((flame C).hom.finite p ≫ (P.jetJ Y p).col (Y.tan p d) ≫
          (ignite P Y i I).toFinite p) ∧
      ∀ d : ℝ,
        let X := (C.buoy Y s).toShore
        let w := Place.finite p
        let F := (powerEval C.R p).flip
        ∀ᶠ t in comap deg atTop, ∀ (z : t w = 0) (_ : 0 ≤ t) (h : (X.X c).High t),
          ∃ g : F.obj (Sheet.base C).lamp ⟶ F.obj ((X.X c).E t), ∀ n,
            g.app n ≫ (F.map ((nominal C).legRes Y s.val I c t)).app n =
              rawFiMap p n f ≫ (F.map ((nominal C).legInc Y s.val I c 0 t)).app n ∧
            ((Sheet.base C).litAt ((powerTower p).obj n)).hom ≫
              g.app n ≫ (F.map ((X.X c).read w d h
                (show 0 ≤ _ from by rw [z, neg_zero]))).app n =
                  v • (e.covers.col Y c p n.unop (sprig p n.unop x) ≫
                    (((X.test p n).X c).band w).jetπ 0 d) := by
  intro c s
  have hc := (e.chamber Y I).mono lo hi le_rfl
  obtain ⟨v,pos,f,eq,k⟩ := e.covers.crestClear (e.legClasp Y I p 0) Y hc
    (e.legFilmZero Y I) (e.legFilm Y I (grid p q) 0)
    _ (e.recites_legLit Y I p) (fun _ h => h) d align
  refine ⟨v,pos,f,?_,e.transmit Y I c p v f k⟩
  have : Subsingleton b.W.α := inferInstanceAs (Subsingleton Unit)
  have place : i ∈ C.model.axes := (e.legAnchor Y I).here (Packet.root_mem _)
  exact clearScale eq <|
    ignite_jet P Y place hp I hi p d (e.legAnchor Y I).root hc.ward
      ((e.legFilmZero Y I).highGlass p)
      ((e.legFilm Y I (grid p q) 0).highGlass p)

end Seats
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
